"""
Hourly watcher for CS / AI / data INTERNSHIPS in Egypt, plus remote ones open to people in Egypt.

Where it looks, every run:
  1. LinkedIn jobs (public guest search, no login): many keyword searches across Egypt, one combined search over
     every listed company (LI_IDS), and remote internships worldwide (each posting is read to see who may apply).
  2. Company careers systems (Workable, Workday, Greenhouse, Ashby, BambooHR, SuccessFactors ...), where one is listed.
  3. Workable's public job board, and Himalayas (remote jobs, with the countries each one accepts).
  4. Google News: announcements such as "X opens summer internship 2027" (rotates through the companies).

It prefers a false hit to a miss: a blocked request is retried, a source that keeps failing is named in the log, and
self_check.txt lists what every source returned, what was kept, and which internships were dropped.

When something NEW appears it writes new_internships.html, emails it, and opens the page in your browser.
all_internships.html always lists everything currently open. watch_log.txt logs each run.

Standard library only. Python 3.9+.

Usage:
    python internship_watcher.py              # normal hourly run
    python internship_watcher.py --no-open    # never open the browser
    python internship_watcher.py --show-all   # treat everything as new (report all open)
    python internship_watcher.py --test       # quick check of every source, change nothing
    python internship_watcher.py --full       # also search the news for every company this run
    python internship_watcher.py --exclude "audit,sap"   # also drop titles with these words (see EXCLUDE_KEYWORDS)
    python internship_watcher.py --test-email   # send one test email and exit

New openings are emailed (Gmail) if WATCHER_EMAIL and WATCHER_APP_PASSWORD are set, to WATCHER_TO or else to
WATCHER_EMAIL. WATCHER_APP_PASSWORD must be a Gmail App Password (16 letters), not the normal Google password.
"""

import argparse
import html
import json
import os
import re
import shutil
import smtplib
import ssl
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta
from email.message import EmailMessage
from email.utils import parsedate_to_datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATE_FILE = HERE / "seen.json"
NEW_REPORT = HERE / "new_internships.html"
ALL_REPORT = HERE / "all_internships.html"
LOG_FILE = HERE / "watch_log.txt"
CHECK_FILE = HERE / "self_check.txt"

NEWS_PER_RUN = 40          # Google News searches each run (all companies every ~5 runs)
MAX_RUN_MINUTES = 40       # sources not reached by then are logged as skipped and go first next run
MAX_AGE_DAYS = 180         # ignore postings older than this
# Openings whose title contains any of these words are dropped (case-insensitive). Add more with --exclude "a,b".
EXCLUDE_KEYWORDS = ["security", "cyber", "infosec", "soc", "siem", "grc", "penetration", "pentest", "ethical hack",
                    "threat", "vulnerability", "malware", "forensic", "أمن المعلومات", "السيبراني"]
TODAY = date.today()


def exclude_re(words):
    # A word matches at a word start ("cyber" catches "Cybersecurity"); words of 3 letters or less must match whole,
    # so "soc" does not catch "Social" or "Society".
    pats = [r"\b" + re.escape(w) + (r"\b" if len(w) <= 3 else "") for w in (w.strip() for w in words) if w]
    return re.compile("|".join(pats), re.I) if pats else re.compile(r"(?!)")


EXCLUDE_RE = exclude_re(EXCLUDE_KEYWORDS)
USER_AGENT = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/131.0 Safari/537.36")

# ---------------------------------------------------------------------------
# What counts as an internship, and which ones go first
# ---------------------------------------------------------------------------
INTERN_RE = re.compile(
    r"\bintern(s|ship|ships)?\b|\btrainee(ship)?s?\b|\bsummer\b|\bco-?op\b|\bstudent\b|"
    r"\bundergrad|\bplacement\b|\bapprentice|\binternee|\bworking student|\bwork experience program|"
    r"تدريب|متدرب|برنامج صيفي", re.I)
NOT_INTERN_RE = re.compile(r"\binternal\b|\binternational\b(?!.*\bintern)|senior|manager|director|head of|"
                           r"lead\b|principal|\bvp\b|supervisor", re.I)
SUMMER_RE = re.compile(r"summer|2027|صيف", re.I)
TECH_ROLE_RE = re.compile(
    r"\b(ai|ml|data|machine learning|deep learning|nlp|computer vision|analytics?|analyst|bi\b|"
    r"software|developer|engineer(ing)?|devops|cloud|cyber|security|it\b|tech|digital|automation|"
    r"python|backend|back-end|frontend|front-end|full ?stack|mobile|android|ios|qa|testing|"
    r"rpa|sap|erp|database|network|infrastructure|product|ux|ui)\b", re.I)
# Internships at companies NOT at the fair are kept only if the title is AI / data / ML (any branch).
AI_RE = re.compile(
    r"\b(ai|a\.i\.|ml|artificial intelligence|machine learning|deep learning|data scien\w*|data analy\w*|"
    r"data engineer\w*|big data|data mining|data annotation|business intelligence|bi|power ?bi|tableau|"
    r"nlp|natural language|computer vision|cv engineer|llms?|generative|gen ?ai|prompt engineer\w*|mlops|"
    r"reinforcement learning|recommend\w* systems?|speech|perception|robotics|analytics|statistic\w*|quant\w*|"
    r"neural|predictive|"
    # agentic AI and the other names companies use for AI / data roles
    r"agentic|ai[- ]?agents?|multi-?agents?|autonomous agents?|agent(ic)? (engineer|developer)\w*|"
    r"rag|retrieval[- ]augmented|langchain|vector (db|database|search)|embeddings?|copilots?|copilot studio|"
    r"chat ?bots?|conversational|virtual assistants?|intelligent automation|cognitive|"
    r"data (&|and) (ai|analytics)|analytics engineer\w*|data platform|data governance|data quality|"
    r"decision scien\w*|applied scien\w*|research scien\w*|machine learning operations|forecast\w*|"
    r"optical character recognition|ocr|image processing|signal processing|knowledge graphs?)\b|"
    r"ذكاء اصطناعي|الذكاء الاصطناعي|تعلم الآلة|التعلم الآلي|علم البيانات|تحليل البيانات|البيانات الضخمة|وكلاء الذكاء", re.I)
NOT_AI_RE = re.compile(r"data entry|\bai (tutor|trainer|teacher)|sales|recruit", re.I)
NOT_CS_RE = re.compile(r"data entry|business development|تطوير الأعمال|marketing|sales|finance|financial|accounting|\btax\b|\bhr\b|human resources|talent|legal|hotel|"
                       r"content (develop|creat|writ)|growth|curriculum|regional network", re.I)
GRAD_RE = re.compile(r"graduate|fresh ?grad|new grad|خريج", re.I)
# Roles a CS student fits. A title must match this (or AI_RE) to be kept.
CS_RE = re.compile(
    r"\b(software|developer|development|programm\w*|computer|cs|it|information technology|data|cyber|security|"
    r"cloud|devops|sre|back-?end|front-?end|full ?-?stack|web|mobile|android|ios|flutter|qa|quality assurance|"
    r"test\w*|automation|network\w*|systems?|sap|erp|crm|dynamics|salesforce|odoo|product|scrum|agile|ux|ui|"
    r"tech\w*|digital|python|java|\.net|react|embedded|iot|blockchain|game|database|sql|infrastructure|"
    r"rpa|integration|cs50|it support|helpdesk|swe|sde|cyber\w*|architect\w*)\b|"
    r"برمج|تطوير البرمجيات|تكنولوجيا المعلومات|نظم المعلومات|حاسب|شبكات|أمن المعلومات|السيبراني", re.I)
# Titles with no role in them ("Intern", "Summer Internship 2027", "GIU Semester Internship").
GENERIC_RE = re.compile(
    r"\b(summer|winter|semester|giu|german international university|internships?|interns?|trainees?|"
    r"program(me)?s?|students?|undergrad\w*|months?|\d+|20\d\d)\b|[-–|()&,:/]", re.I)
# Fair companies known for AI / data tracks: their results are listed first.
AI_FIRST = {20, 86, 72, 27, 61, 67, 30, 85, 11, 66, 38, 116, 131}
# Companies you asked to watch closely: Deloitte, Hitachi Energy, Money Fellows, PwC, SAP, Henkel. Their jobs come
# right after AI roles, and their CS / tech graduate programmes are listed too (own section: most need a degree).
PRIORITY = {27, 52, 61, 72, 116, 131}
GRAD_PROG_RE = re.compile(r"graduate (development |trainee )?program(me)?|\bgdp\b|graduate trainee", re.I)
EGYPT_RE = re.compile(r"egypt|cairo|giza|alexandria|\balex\b|october|new capital|sheikh zayed|tagamo|maadi|"
                      r"nasr city|heliopolis|helwan|obour|badr city|ramadan|sadat city|sharkia|suez|sokhna|port said|"
                      r"mansoura|tanta|menia|minya|sohag|assiut|luxor|aswan|hurghada|sharm|gouna|remote|hybrid|"
                      r"مصر|القاهرة", re.I)

# ---------------------------------------------------------------------------
# The 89 fair exhibitors.
#   name      : as on the flyer
#   match     : regex matched against the COMPANY field of a job (LinkedIn / Wuzzuf)
#   search    : what to type into LinkedIn / Google News for this company
#   kind      : tech | consulting | bank | industry | fmcg | real-estate | hotel | public | edu | design | other
#   careers   : careers pages / applicant systems to read directly. Recognised automatically:
#               apply.workable.com/<slug>, *.myworkdayjobs.com/<site>, boards.greenhouse.io/<slug>,
#               jobs.lever.co/<slug>, jobs.smartrecruiters.com/<slug>, SuccessFactors career sites,
#               anything else is read as a plain web page (job links + JSON-LD JobPosting).
# ---------------------------------------------------------------------------
def C(num, name, match, search, kind, careers=()):
    return {"num": num, "name": name, "match": re.compile(match, re.I), "search": search,
            "kind": kind, "careers": list(careers)}


COMPANIES = [
    C(1, "ARIA Technologies (Advanced Robotics for Industrial Automation)", r"\baria\b.*(tech|robot)|advanced robotics for industrial", "ARIA Technologies", "tech"),
    C(2, "Agthia Group", r"\bagthia\b", "Agthia", "fmcg"),
    C(3, "Al Ahli Bank of Kuwait - Egypt", r"al ahli bank of kuwait|\babk\b", "Al Ahli Bank of Kuwait Egypt", "bank"),
    C(4, "AmCham Egypt", r"american chamber of commerce in egypt|\bamcham\b", "AmCham Egypt", "public"),
    C(5, "Arab African International Bank (AAIB)", r"arab african international bank|\baaib\b", "Arab African International Bank", "bank"),
    C(6, "Arab Bank", r"^arab bank\b", "Arab Bank Egypt", "bank"),
    C(7, "Arabco Developments", r"\barabco\b", "Arabco Developments", "real-estate"),
    C(8, "Arabtec Construction", r"\barabtec\b", "Arabtec Construction", "industry"),
    C(9, "Atlas Copco", r"\batlas copco\b", "Atlas Copco", "industry"),
    C(10, "Attijariwafa Bank Egypt", r"attijariwafa", "Attijariwafa Bank Egypt", "bank"),
    C(11, "AvidBeam Technologies", r"\bavidbeam\b", "AvidBeam", "tech"),
    C(12, "AXA Life", r"^axa\b(?!.*one ?health)", "AXA Egypt", "bank"),
    C(13, "AXA OneHealth", r"axa one ?health", "AXA OneHealth", "bank"),
    C(14, "Bank NXT", r"bank ?nxt", "Bank NXT", "bank"),
    C(15, "Banque du Caire", r"banque du caire", "Banque du Caire", "bank"),
    C(16, "Better Home Group", r"better home", "Better Home Group", "real-estate"),
    C(17, "Black and Romans Machinery", r"black (and|&) romans", "Black and Romans", "industry"),
    C(18, "Breathe Ltd", r"^breathe\b", "Breathe Egypt", "other"),
    C(19, "BYIT", r"^byit\b|\bb\.?y\.?i\.?t\b", "BYIT Egypt", "tech"),
    C(20, "Capgemini Egypt", r"\bcapgemini\b", "Capgemini", "tech",
      careers=['sf:https://careers.capgemini.com']),
    C(21, "Central Bank of Egypt", r"central bank of egypt", "Central Bank of Egypt", "bank"),
    C(22, "Clorox Egypt", r"\bclorox\b", "Clorox", "fmcg",
      careers=[]),  # clorox.wd1 Workday answers 429 to every script request
    C(23, "Coca-Cola HBC", r"coca-?cola hbc|coca-?cola hellenic", "Coca-Cola HBC Egypt", "fmcg"),
    C(24, "Coldwell Banker", r"coldwell banker", "Coldwell Banker Egypt", "real-estate"),
    C(25, "Credit Agricole", r"cr[eé]dit agricole", "Credit Agricole Egypt", "bank"),
    C(26, "Dabur", r"^dabur\b", "Dabur Egypt", "fmcg"),
    C(27, "Deloitte", r"\bdeloitte\b", "Deloitte Egypt", "consulting",
      careers=['deloitte:']),
    C(28, "Deraya Insurance Brokerage", r"\bderaya\b", "Deraya Insurance Brokerage", "bank"),
    C(29, "Digital Hub", r"^digital ?hub\b", "Digital Hub Egypt", "tech"),
    C(30, "Etisalat (e& Egypt)", r"etisalat|^e&|\be& egypt", "e& Egypt", "tech"),
    C(31, "EBank", r"^ebank\b|export development bank of egypt|\bebe\b", "EBank Egypt", "bank"),
    C(32, "EDECS", r"\bedecs\b", "EDECS", "industry"),
    C(33, "EGA", r"^ega\b|\begyptian gas association\b", "EGA Egypt", "other"),
    C(34, "EgyProperty", r"egy ?property", "EgyProperty", "real-estate"),
    C(35, "Egyptian Competition Authority", r"egyptian competition authority|\beca\b.*competition", "Egyptian Competition Authority", "public"),
    C(36, "Egytrans NOSCO", r"egytrans|\bnosco\b", "Egytrans", "industry"),
    C(37, "EISAC Automation", r"\beisac\b", "EISAC Automation", "tech"),
    C(38, "Ejada Systems", r"\bejada\b", "Ejada Systems", "tech"),
    C(39, "El-Tawheed for Advanced Industries", r"el-? ?tawheed|al ?tawheed", "El Tawheed Advanced Industries", "industry"),
    C(40, "Electrolux", r"\belectrolux\b", "Electrolux Egypt", "industry"),
    C(41, "Elsaba Autoservice", r"el ?saba", "Elsaba Automotive", "industry"),
    C(42, "Elsewedy Electric", r"el ?sewedy", "Elsewedy Electric", "industry"),
    C(43, "EVA Pharma", r"\beva ?pharma\b", "EVA Pharma", "industry"),
    C(44, "Fixed Misr", r"fixed ?misr", "Fixed Misr", "tech"),
    C(45, "Four Seasons Hotel Cairo at Nile Plaza", r"four seasons", "Four Seasons Cairo", "hotel",
      careers=['https://fourseasons.wd3.myworkdayjobs.com/search']),
    C(46, "GB Corp", r"^gb ?(corp|auto)\b|ghabbour", "GB Corp", "industry"),
    C(47, "General Motors Egypt", r"general motors|^gm\b", "General Motors Egypt", "industry",
      careers=['https://generalmotors.wd5.myworkdayjobs.com/Careers_GM']),
    C(48, "German International University", r"german international university", "German International University", "edu"),
    C(49, "German University in Cairo", r"german university in cairo|\bguc\b", "German University in Cairo", "edu"),
    C(50, "Guardian Glass", r"guardian (glass|industries)", "Guardian Glass Egypt", "industry"),
    C(51, "Hiryo", r"\bhiryo\b", "Hiryo", "other"),
    C(52, "Hitachi Energy", r"hitachi energy", "Hitachi Energy Egypt", "industry",
      careers=['hitachienergy:']),  # hitachienergy.com's own job list: every job in Egypt (its Workday refuses scripts)
    C(53, "Hitachi Rail", r"hitachi rail", "Hitachi Rail Egypt", "industry"),
    C(54, "ITIDA", r"\bitida\b|information technology industry development agency", "ITIDA", "public"),
    C(55, "KADesigns", r"\bka ?designs?\b", "KADesigns", "design"),
    C(56, "Karm", r"^karm ?(solar)?\b", "Karm Egypt", "other"),
    C(57, "Kayan Group", r"^kayan\b", "Kayan Group Egypt", "other"),
    C(58, "Kraft Heinz", r"kraft ?heinz", "Kraft Heinz Egypt", "fmcg",
      careers=['https://heinz.wd1.myworkdayjobs.com/KraftHeinz_Careers']),
    C(59, "Lime Consumer Finance", r"\blime\b.*financ|lime consumer", "Lime Consumer Finance", "bank"),
    C(60, "Loynova Commercial & Design", r"\bloynova\b", "Loynova", "design"),
    C(61, "Money Fellows", r"money ?fellows", "Money Fellows", "tech",
      careers=['https://careers.moneyfellows.com/postings.json']),
    C(62, "Mountain View", r"mountain view", "Mountain View Egypt", "real-estate"),
    C(63, "NARA", r"^nara\b", "Nara Egypt", "other"),
    C(64, "National Bank of Egypt", r"national bank of egypt|\bnbe\b", "National Bank of Egypt", "bank"),
    C(65, "Nations of Sky", r"nations of sky", "Nations of Sky", "real-estate"),
    C(66, "Nawy Real Estate", r"^nawy\b", "Nawy", "tech",
      careers=['https://apply.workable.com/nawy-real-estate']),
    C(67, "Orange Egypt", r"^orange\b", "Orange Egypt", "tech"),
    C(68, "Palma", r"^palma\b", "Palma Egypt", "other"),
    C(69, "Parkville", r"park ?ville", "Parkville Egypt", "real-estate"),
    C(70, "PepsiCo", r"\bpepsico\b", "PepsiCo Egypt", "fmcg",
      careers=['jibe:https://www.pepsicojobs.com']),
    C(71, "Prime Group", r"^prime (group|holding|holdings)\b", "Prime Group Egypt", "other"),
    C(72, "PwC ETIC", r"\bpwc\b|pricewaterhouse", "PwC Egypt", "consulting",
      careers=['https://pwc.wd3.myworkdayjobs.com/Global_Experienced_Careers', 'https://pwc.wd3.myworkdayjobs.com/Global_Campus_Careers',
               'sf:https://careers.pwc.com']),  # Workday = ETIC (tech centre) jobs; careers.pwc.com = other PwC Egypt jobs
    C(73, "Rasha Pasha Studio", r"rasha pasha", "Rasha Pasha Studio", "design"),
    C(74, "Saint-Gobain", r"saint-? ?gobain", "Saint-Gobain Egypt", "industry"),
    C(75, "Schneider Electric", r"schneider electric", "Schneider Electric Egypt", "industry",
      careers=['jibe:https://careers.se.com']),
    C(76, "Shehab Engineering", r"shehab", "Shehab Engineering", "industry"),
    C(77, "SHM Industries", r"^shm\b", "SHM Industries", "industry"),
    C(78, "Simon-Kucher Engine", r"simon-? ?kucher", "Simon-Kucher", "consulting"),
    C(79, "SMG", r"^smg\b", "SMG Egypt", "other"),
    C(80, "STM.Studio", r"stm\.? ?studio", "STM Studio", "design"),
    C(81, "Tanmeyah", r"tanmeyah|tanmeya", "Tanmeyah", "bank"),
    C(82, "The Address Investments", r"the address investments", "The Address Investments", "real-estate"),
    C(83, "German-Arab Chamber of Industry and Commerce (AHK)", r"german-? ?arab chamber|\bahk\b", "German-Arab Chamber of Industry and Commerce", "public"),
    C(84, "United ATS", r"united ats", "United ATS", "other"),
    C(85, "Vodafone Egypt", r"^vodafone\b", "Vodafone Egypt", "tech",
      careers=['sf:https://opportunities.vodafone.com']),
    C(86, "_VOIS", r"(?<![a-z])_?vois\b|vodafone intelligent solutions", "_VOIS", "tech"),
    C(87, "Waffarha", r"waffarha", "Waffarha", "tech"),
    C(88, "Waldorf Astoria Cairo Heliopolis", r"waldorf astoria|\bhilton\b", "Waldorf Astoria Cairo", "hotel"),
    C(89, "ZWorld Holding", r"\bz ?world\b", "ZWorld Holding", "other"),
]

# ---------------------------------------------------------------------------
# Not at the fair, but every CS internship there counts (section "Big tech and AI companies"):
# global tech companies hiring in Egypt, and Egyptian tech / AI / data companies and startups.
# Most are found through LinkedIn and Workable's public board; a few careers sites are read directly
# (many big-tech Workday sites answer 429 to scripts, so they are left to LinkedIn).
# ---------------------------------------------------------------------------
def T(num, name, match, kind, careers=(), search=None):
    return C(num, name, match, search or re.split(r" \(| /", name)[0], kind, careers)


TARGETS = [
    T(101, "Amazon / AWS", r"^amazon\b|^aws\b|amazon web services", "bigtech",
      careers=["amazon.jobs"]),
    T(102, "Microsoft", r"^microsoft\b", "bigtech", careers=["pcsx:apply.careers.microsoft.com|microsoft.com"]),
    T(103, "Google", r"^google\b", "bigtech"),
    T(104, "Meta", r"^meta\b", "bigtech"),
    T(105, "IBM", r"^ibm\b", "bigtech"),
    T(106, "Oracle", r"^oracle\b", "bigtech", careers=["oracle:"]),
    T(107, "Siemens (incl. Siemens EDA / Digital Industries Software)", r"^siemens\b|mentor graphics", "bigtech"),
    T(108, "Valeo", r"^valeo\b", "bigtech", careers=["https://valeo.wd3.myworkdayjobs.com/valeo_jobs"]),
    T(109, "Dell Technologies", r"^dell\b", "bigtech"),
    T(110, "Intel", r"^intel( corporation)?$", "bigtech", careers=["https://intel.wd1.myworkdayjobs.com/External"]),
    T(111, "NVIDIA", r"^nvidia\b", "bigtech", careers=["https://nvidia.wd5.myworkdayjobs.com/NVIDIAExternalCareerSite"]),
    T(112, "Synopsys", r"^synopsys\b", "bigtech"),
    T(113, "Cadence", r"^cadence( design)?\b", "bigtech", careers=["https://cadence.wd1.myworkdayjobs.com/External_Careers"]),
    T(114, "Cisco", r"^cisco\b", "bigtech"),
    T(115, "Huawei", r"^huawei\b", "bigtech"),
    T(116, "SAP", r"^sap\b", "bigtech", careers=["sapjobs:"]),
    T(117, "Expedia Group", r"^expedia\b", "bigtech", careers=["https://expedia.wd108.myworkdayjobs.com/search"]),
    T(118, "Uber", r"^uber\b", "bigtech"),
    T(119, "Careem", r"^careem\b", "bigtech", careers=["https://boards.greenhouse.io/careem"]),
    T(120, "Ericsson", r"^ericsson\b", "bigtech", careers=["pcsx:jobs.ericsson.com|ericsson.com"]),
    T(121, "Nokia", r"^nokia\b", "bigtech"),
    T(122, "Analog Devices", r"analog devices", "bigtech", careers=["https://analogdevices.wd1.myworkdayjobs.com/External"]),
    T(123, "Teradata", r"^teradata\b", "bigtech"),
    T(124, "SAS", r"^sas( institute)?$", "bigtech"),
    T(125, "Visa", r"^visa$", "bigtech", careers=["https://visa.wd5.myworkdayjobs.com/Visa"]),
    T(126, "Mastercard", r"^mastercard\b", "bigtech", careers=["https://mastercard.wd1.myworkdayjobs.com/CorporateCareers"]),
    T(127, "Accenture", r"^accenture\b", "consulting"),
    T(128, "EY", r"^ey\b|ernst ?(&|and) ?young", "consulting", careers=["sf:https://careers.ey.com"]),
    T(129, "KPMG", r"^kpmg\b", "consulting"),
    T(130, "Andela", r"^andela\b", "bigtech"),
    T(131, "Henkel", r"^henkel\b", "bigtech", careers=["henkel:"]),  # AI / data / IT hub in Cairo; site shows scripts a bot check since Dec 2026, LinkedIn covers it
    T(150, "Instabug", r"^(instabug|luciq)\b", "egypt-tech", careers=["bamboohr:instabug"]),
    T(151, "Fawry", r"^fawry\b", "egypt-tech"),
    T(152, "Paymob", r"^paymob\b", "egypt-tech"),
    T(153, "valU", r"^valu\b", "egypt-tech"),
    T(154, "MNT-Halan", r"halan\b", "egypt-tech"),
    T(155, "Swvl", r"^swvl\b", "egypt-tech"),
    T(156, "Breadfast", r"^breadfast\b", "egypt-tech"),
    T(157, "Vezeeta", r"^vezeeta\b", "egypt-tech"),
    T(158, "Rabbit", r"^rabbit( mart)?$", "egypt-tech"),
    T(159, "Thndr", r"^thndr\b", "egypt-tech", careers=["ashby:thndr"]),
    T(160, "Khazna", r"^khazna\b", "egypt-tech"),
    T(161, "Synapse Analytics", r"synapse analytics", "egypt-tech", careers=["recruitee:synapseanalytics"]),
    T(162, "Brightskies", r"^brightskies\b", "egypt-tech"),
    T(163, "Si-Vision", r"^si-? ?vision\b", "egypt-tech"),
    T(164, "Giza Systems", r"giza systems", "egypt-tech"),
    T(165, "IST Networks", r"\bist networks\b", "egypt-tech"),
    T(166, "ITWorx", r"^itworx\b", "egypt-tech"),
    T(167, "Sumerge", r"^sumerge\b", "egypt-tech"),
    T(168, "Raya IT", r"^raya (it|information|holding|corporate)", "egypt-tech"),
    T(169, "InstaDeep", r"^instadeep\b", "egypt-tech"),
    T(170, "elmenus", r"^elmenus\b", "egypt-tech"),
    T(171, "Trella", r"^trella\b", "egypt-tech"),
    T(172, "MaxAB", r"^maxab\b", "egypt-tech"),
    T(173, "Wuilt", r"^wuilt\b", "egypt-tech"),
    T(174, "Bosta", r"^bosta\b", "egypt-tech", careers=["bamboohr:bosta"]),
    T(175, "Robusta", r"^robusta\b", "egypt-tech"),
    T(176, "Sprints", r"^sprints\b", "egypt-tech"),
    T(177, "Avelabs", r"^avelabs\b", "egypt-tech"),
    T(178, "Applied Innovation Center (AIC)", r"applied innovation cent", "egypt-tech"),
    T(179, "Lucidya", r"^lucidya\b", "egypt-tech", careers=["https://apply.workable.com/lucidya"]),
    T(180, "Valify", r"^valify\b", "egypt-tech"),
    T(181, "Intixel", r"^intixel\b", "egypt-tech"),
    T(182, "Rology", r"^rology\b", "egypt-tech"),
    T(183, "Yodawy", r"^yodawy\b", "egypt-tech"),
    T(184, "Dsquares", r"^dsquares\b", "egypt-tech", careers=["bamboohr:dsquares"]),
    T(185, "Cartona", r"^cartona\b", "egypt-tech"),
    T(186, "Koinz", r"^koinz\b", "egypt-tech"),
    T(187, "Valeo Egypt", r"^valeo egypt\b", "egypt-tech"),
    T(188, "Siemens Digital Industries Software Egypt", r"siemens digital industries software egypt", "egypt-tech"),
]
TARGETS = [t for t in TARGETS if t["num"] not in (187, 188)]  # covered by the Valeo / Siemens patterns above
TARGETS += [
    T(200, "Intella", r"^intella$", "egypt-ai", careers=[], search="Intella"),
    T(201, "Sarmad", r"^sarmad$", "egypt-ai", careers=[], search="Sarmad"),
    T(202, "AlgoDriven", r"^algo ?driven\b", "egypt-ai", careers=["ashby:algodriven"], search="AlgoDriven"),
    T(203, "Jadeer", r"^jadeer\b", "egypt-ai", careers=[], search="Jadeer"),
    T(204, "Centro CDX", r"^centro ?cdx\b", "egypt-ai", careers=[], search="Centro CDX"),
    T(205, "Mondia", r"^mondia( group| digital| media)?$", "egypt-ai", careers=["https://apply.workable.com/mondia-group"], search="Mondia"),
    T(206, "Smart Technology Solutions", r"^smart technology solutions( sts)?$", "egypt-ai", careers=[], search="Smart Technology Solutions"),
    T(207, "Infomineo", r"^infomineo\b", "egypt-ai", careers=["https://apply.workable.com/infomineo"], search="Infomineo"),
    T(208, "Kasha", r"^kasha( global| technologies| egypt)?$", "egypt-ai", careers=[], search="Kasha"),
    T(209, "AIS (Advanced Integrated Systems)", r"^ais$|^advanced integrated systems", "egypt-ai", careers=[], search="AIS"),
    T(210, "PaxeraHealth", r"^paxera", "egypt-ai", careers=[], search="PaxeraHealth"),
    T(211, "SDG Group", r"^sdg group\b", "egypt-ai", careers=[], search="SDG Group"),
    T(212, "Marketeers Research", r"^marketeers research\b", "egypt-ai", careers=[], search="Marketeers Research"),
    T(213, "FlairsTech", r"^flairs ?tech\b", "egypt-ai", careers=[], search="FlairsTech"),
    T(214, "Lamdax", r"^lamda ?x\b", "egypt-ai", careers=["https://apply.workable.com/lamdax"], search="Lamdax"),
    T(215, "Modern Telecom Systems", r"modern telecom systems", "egypt-ai", careers=[], search="Modern Telecom Systems"),
    T(216, "Systems Limited", r"^systems (limited|ltd)\b", "egypt-ai", careers=[], search="Systems Limited"),
    T(217, "Property Finder", r"^property ?finder\b", "egypt-ai", careers=[], search="Property Finder"),
    T(218, "WideBot", r"^wide ?bot\b", "egypt-ai", careers=[], search="WideBot"),
    T(220, "Optomatica", r"^optomatica\b", "egypt-ai", careers=[], search="Optomatica"),
    T(221, "Integrant", r"^integrant\b", "egypt-ai", careers=["https://apply.workable.com/integrant"], search="Integrant"),
    T(222, "Si-Ware Systems", r"^si-?ware\b", "egypt-ai", careers=[], search="Si-Ware Systems"),
    T(223, "Smart Eye (Affectiva)", r"^smart eye$|^affectiva\b", "egypt-ai", careers=[], search="Smart Eye"),
    T(224, "DevisionX", r"^devisionx\b", "egypt-ai", careers=[], search="DevisionX"),
    T(225, "Digified", r"^digified\b", "egypt-ai", careers=[], search="Digified"),
    T(226, "Nagwa", r"^nagwa\b", "egypt-ai", careers=[], search="Nagwa"),
    T(227, "Link Development", r"^link ?development\b", "egypt-ai", careers=[], search="Link Development"),
    T(228, "Cequens", r"^cequens\b", "egypt-ai", careers=[], search="Cequens")
]
ALL_COMPANIES = COMPANIES + TARGETS
# Egyptian companies focused on AI / ML, or hiring for it, and the ones you picked: their own section at the top.
EGYPT_AI = {11, 23, 38, 43, 61, 66, 67, 102, 105, 107, 108, 112, 150, 151, 152, 153, 154, 155, 156, 159, 160, 161, 162, 164, 166, 167, 169, 170, 174, 177, 178, 179, 180, 181, 182, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 220, 221, 222, 223, 224, 225, 226, 227, 228}
# LinkedIn's own company ids (looked up by name in Dec 2026), so one search covers every company here at once.
LI_IDS = {
    1: [30750663, 2625206, 6615761],
    2: [388757, 102448312, 6115487],
    3: [18072449],
    4: [912103, 64969158, 111146167],
    5: [99117],
    6: [8123, 105868688, 10824118],
    7: [71703708],
    8: [771867, 34460090],
    9: [4804, 93389372, 10442642],
    10: [18419828],
    11: [5339391],
    12: [2221, 11813143, 11149],
    14: [86815456],
    15: [700705, 103186956],
    16: [20274387, 22064147, 101636880],
    17: [18751868],
    18: [2237549, 81515464, 7686079],
    19: [100722202, 141974069, 14616684],
    20: [157240, 72092703, 1075],
    21: [299908, 104336509],
    22: [166360, 83064190, 101208722],
    23: [5596, 105091389],
    24: [1089761],
    25: [554266, 97826557],
    26: [8298381],
    27: [1038, 2449847, 11753686],
    28: [10164619],
    29: [79759036, 76117179, 99947184],
    30: [777868],
    31: [11740197, 9228526, 110101],
    32: [18239513, 145403056, 104278562],
    33: [2521329, 36130850, 1179218],
    34: [37568216],
    35: [1255320],
    36: [135485, 106306693, 2813665],
    37: [12984141],
    38: [31293, 107015228, 107012776],
    39: [99829354, 109720925],
    40: [3469, 3473, 1538991],
    41: [10189980],
    42: [295066, 105407163, 2590531],
    43: [1242121, 111994914, 109074277],
    44: [74489316],
    45: [163883, 88285494, 95954436],
    46: [738670],
    47: [1472, 6195006, 1888585],
    48: [67751652, 83510763, 112231825],
    49: [34787, 11738243, 42399713],
    50: [42736462, 12604455, 2566582],
    51: [79117284, 26416729, 144280582],
    52: [76171420, 5056266],
    53: [35647382, 2226252, 77188685],
    54: [2739637, 106138799, 108595560],
    56: [2804158, 18847134],
    57: [92929259, 25014144, 71688561],
    58: [164197, 84324689, 92396],
    60: [70448384],
    61: [5213316, 17748603],
    62: [5092632, 457381, 135217557],
    63: [147013440, 81363654, 28735220],
    64: [393986, 31185515, 18003084],
    65: [105712709, 115804005],
    66: [7937336, 26826999, 104339459],
    67: [8331, 80134737, 27167031, 80727268, 91374253],
    68: [71123227, 3571553, 101942300],
    69: [18578166, 107556144, 1367060],
    70: [1431, 9494895, 7579371],
    71: [26624380, 27241219, 53393317],
    72: [5060689, 3039585, 146884778, 10383838],
    74: [11430223, 27202493, 111732599],
    75: [18385003, 94151822],
    76: [28886263, 4857297, 94848610],
    77: [70384848, 34821468, 134233913],
    78: [9546],
    79: [101355515],
    80: [101846194, 33921305, 14398352],
    81: [1043448, 93155040, 17975707],
    82: [18434357, 108207947, 72487933],
    83: [18194037],
    85: [1217, 14439560, 29318725],
    86: [167822, 11059787, 109170928],
    87: [18766017],
    88: [92483125],
    101: [1586, 2382910, 6442186],
    102: [1035, 18201534, 110777427],
    103: [1441, 1594050, 14547137],
    104: [10667, 487488, 102405866],
    105: [1009, 106568322, 539407],
    106: [1028, 29078155, 970250],
    107: [1043, 607957, 157241, 28423178, 11455, 71273635],
    108: [2669, 76935597, 575480],
    109: [15088102, 18061240, 106859653],
    110: [1053],
    111: [3608, 10200224, 110214679],
    112: [2457, 5905762, 13591288],
    113: [2157, 74884472, 101678638],
    114: [1063, 16202254, 92950],
    115: [3014, 16195307, 18653522],
    116: [1115, 74481653, 166185],
    117: [2751, 142950997, 33230978],
    118: [1815218, 18063152, 106863501],
    119: [2852511, 19858036, 37717209],
    120: [1060, 3324764, 4035717],
    121: [1070, 108319441, 7545],
    122: [3450, 76137715, 109545797],
    123: [1466, 101519173, 90478337],
    124: [1491],
    125: [2190],
    126: [3015, 1122260, 2582575],
    127: [1033, 85405652, 10337185],
    128: [1073, 9519, 107444217],
    129: [1079, 2525300, 9499295],
    130: [5351527, 467136, 85354647],
    131: [258644, 35462514, 33190857],
    150: [3047747],
    151: [14045002, 43276543, 91026613],
    152: [18057791, 103156395, 83018397],
    153: [28657144, 93257271, 101457450],
    154: [73996317],
    155: [17895012, 80257628],
    156: [17951779, 91048659, 11223206],
    157: [2574992, 91043908],
    158: [72707887, 73931443, 92538411],
    159: [36989216, 30075327, 92448220],
    160: [35672226, 8230395, 126214124],
    161: [28122783, 18942668, 95044103],
    162: [9315800, 53121169, 90677755],
    163: [209215, 105143466, 3622053],
    164: [28195, 83508679],
    165: [117429],
    166: [10046, 5043674, 15230528],
    167: [108462, 135233921, 35814868],
    168: [91588167, 85204034, 101461559],
    169: [15189276],
    170: [1940394],
    171: [18924333, 5902262, 7081670],
    172: [33279384, 123203962, 109398088],
    173: [11392100],
    174: [10789761, 102652360, 2033786],
    175: [90616588, 77652374, 74568336],
    176: [35467795, 10797160, 73233171],
    177: [2395730],
    178: [65741653, 112328385],
    179: [13177839, 103595883, 109810860],
    180: [3624378, 45194270, 106220653],
    181: [12617342],
    182: [18320367],
    183: [18450354],
    184: [2659609],
    185: [13038074],
    186: [18365491, 70416055, 93812092],
    200: [71224332, 102213969, 3628729],
    201: [79814253, 87098423, 111971591],
    202: [13218845],
    203: [8766640, 94811493, 17923942],
    205: [2346659],
    206: [2992970, 110866958, 89296263],
    207: [2416143],
    208: [81326519, 37251633, 112769089],
    209: [883925, 589508, 415479],
    210: [2294557, 76150192, 108296901],
    211: [21693, 19211005, 107052682],
    212: [2503606],
    213: [18786331, 104128464],
    214: [115811076],
    215: [18457065],
    216: [15350, 78995013, 9206535],
    217: [2255537, 86087490, 25175337],
    218: [17907434],
    220: [18204426],
    221: [243204, 31429584, 1610413],
    222: [621337],
    223: [123593, 102755024, 102200412],
    224: [18327155],
    225: [102300545, 34909808, 28676629],
    226: [10219434, 27166877, 100283752],
    227: [145787, 102385810, 2310790],
    228: [2529067]
}
# Arabic spellings some postings use for the company.
ARABIC_NAMES = {"أورنج": "Orange", "اورنج": "Orange", "فودافون": "Vodafone", "اتصالات": "Etisalat", "فوري": "Fawry",
                "باي موب": "Paymob", "ناوي": "Nawy", "حالا": "Halan", "إيفا فارما": "EVA Pharma", "ايفا فارما": "EVA Pharma",
                "بنك مصر": "Banque Misr", "البنك الأهلي المصري": "National Bank of Egypt", "كوكاكولا": "Coca-Cola HBC",
                "السويدي": "Elsewedy Electric", "مايكروسوفت": "Microsoft", "جيزة سيستمز": "Giza Systems",
                "بنك القاهرة": "Banque du Caire", "راية": "Raya Holding", "بريدفاست": "Breadfast"}


KIND_RANK = {"egypt-ai": 0, "bigtech": 0, "egypt-tech": 0, "tech": 0, "consulting": 1, "bank": 2, "industry": 3, "fmcg": 3, "public": 4,
             "real-estate": 5, "other": 5, "hotel": 6, "edu": 6, "design": 6}


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------
def log(msg):
    line = f"[{datetime.now():%Y-%m-%d %H:%M}] {msg}"
    print(line)
    with LOG_FILE.open("a", encoding="utf-8") as f:
        f.write(line + "\n")


class RateLimited(Exception):
    pass


# Seconds between two requests to one site, all its subdomains together (1 s for any other host).
HOST_GAP = {"linkedin.com": 4, "workable.com": 5, "myworkdayjobs.com": 5}
_next_slot, _slot_lock = {}, threading.Lock()
DEADLINE = [float("inf")]


class OutOfTime(Exception):
    pass


def pace(url):
    host = urllib.parse.urlsplit(url).hostname or ""
    host = next((site for site in HOST_GAP if ("." + host).endswith("." + site)), host)
    with _slot_lock:
        at = max(time.monotonic(), _next_slot.get(host, 0))
        _next_slot[host] = at + HOST_GAP.get(host, 1)
    time.sleep(max(0, at - time.monotonic()))


def backoff(attempt, retry_after=None):
    """What the site asked for in Retry-After, else 15 / 30 / 60 s. None: it wants longer than a run can wait."""
    wait = int(retry_after) if (retry_after or "").strip().isdigit() else (15, 30, 60)[min(attempt, 2)]
    return max(wait, 1) if wait <= 120 else None


def fetch(url, timeout=25, data=None, headers=None, retries=3, rest=None):
    """rest: seconds to wait after a 429 that has no Retry-After (default 15 / 30 / 60)."""
    h = {"User-Agent": USER_AGENT, "Accept-Language": "en,ar;q=0.8"}
    h.update(headers or {})
    body = json.dumps(data).encode() if isinstance(data, (dict, list)) else data
    if isinstance(data, (dict, list)):
        h.setdefault("Content-Type", "application/json")
    req = urllib.request.Request(url, data=body, headers=h)
    few = min(retries, getattr(TALLY, "retries", retries))  # for errors and timeouts; a 429 always gets every try
    for attempt in range(retries + 1):
        if time.monotonic() > DEADLINE[0]:
            raise OutOfTime("run time limit reached")
        pace(url)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                charset = resp.headers.get_content_charset() or "utf-8"
                return resp.read(30_000_000).decode(charset, errors="replace")
        except urllib.error.HTTPError as e:
            if e.code not in (429, 999, 500, 502, 503, 504):
                raise
            limited = e.code in (429, 999)
            wait = backoff(attempt, e.headers.get("Retry-After") or (str(rest) if rest and limited else None))
            if attempt >= (retries if limited else few) or wait is None or (attempt and e.code == 429 and getattr(TALLY, "later", False)):
                if limited:
                    raise RateLimited(f"HTTP {e.code} (rate limited)")
                raise
            time.sleep(wait)
        except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
            if isinstance(getattr(e, "reason", None), ssl.SSLCertVerificationError) and data is None:
                return fetch_curl(url, h)
            if attempt >= few:
                raise
            time.sleep(backoff(attempt))


def fetch_curl(url, headers):
    """henkel.com sends an incomplete certificate chain: Python rejects it, Windows doesn't. Windows' own curl.exe
    checks the certificate against the Windows certificate store, so the connection is still verified."""
    curl = shutil.which("curl")
    if not curl:
        raise ConnectionError("certificate not accepted, and curl is not installed")
    cmd = [curl, "-sSL", "--proto", "=https", "--proto-redir", "=https", "--max-time", "40", "-w", "\n%{http_code}"]
    for k, v in headers.items():
        cmd += ["-H", f"{k}: {v}"]
    r = subprocess.run(cmd + ["--", url], capture_output=True, timeout=60,
                       creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    body, _, code = r.stdout.decode("utf-8", errors="replace").rpartition("\n")
    if r.returncode != 0 or not code.isdigit():
        raise ConnectionError("curl: " + r.stderr.decode(errors="replace").strip()[:200])
    if code in ("429", "999"):
        raise RateLimited(f"HTTP {code} (rate limited)")
    if int(code) >= 400:
        raise ConnectionError(f"HTTP {code}")
    return body


def clean(text):
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", text or ""))).strip()


def other_company(name):
    """A company that isn't at the fair (shown in the 'Other companies: AI / data / ML' section)."""
    return {"num": 0, "name": clean(name) or "Unknown company", "kind": "other-ai", "search": "", "careers": []}


def scope_for(company_name, title):
    """Listed company -> any internship. Any other company -> only AI / data / ML / software / IT internships."""
    comp = company_for(company_name)
    if comp:
        return comp
    if (AI_RE.search(title) and not NOT_AI_RE.search(title)) or (CS_RE.search(title) and not NOT_CS_RE.search(title)) \
            or not GENERIC_RE.sub(" ", title).strip():  # "Internship Program": no role named, so worth a look
        return other_company(company_name)
    return None


def company_for(name):
    name = clean(name)
    name = next((en for ar, en in ARABIC_NAMES.items() if ar in name), name)
    # "Intel Egypt", "Visa - Egypt LLC" -> also try the bare name
    bare = re.sub(r"[\s,.\-–(|]+(egypt|cairo|mena|llc|ltd|inc|s\.?a\.?e|co|group|careers|مصر)\b[.)]*", "", name, flags=re.I)
    for n in dict.fromkeys((name, bare)):
        for c in ALL_COMPANIES:
            if c["match"].search(n):
                return c
    return None


def title_key(company, title):
    t = re.sub(r"[^a-z0-9؀-ۿ]+", " ", title.lower()).strip()
    return f"{company['num'] or 'x:' + company['name'].lower()}|{t}"


def old_season(title):
    """'Summer Internship 2026' once that summer is over, or any title whose newest year has passed."""
    years = [int(y) for y in re.findall(r"\b20\d\d\b", title)]
    if not years or max(years) > TODAY.year or re.search(r"winter", title, re.I):
        return False  # winter 2026/27 programmes say 2026 too
    return max(years) < TODAY.year or bool(TODAY.month >= 9 and re.search(r"summer|spring|صيف", title, re.I))


def is_internship(title):
    if not INTERN_RE.search(title):
        return False
    # "Senior Intern Coordinator", "Internal Auditor" etc.
    if NOT_INTERN_RE.search(title) and not re.search(r"\bintern(ship)?s?\b|trainee|summer", title, re.I):
        return False
    if re.search(r"\b(senior|director|head of)\b", title, re.I):
        return False
    if re.search(r"\bmanager\b", title, re.I) and not re.search(r"\bintern(ship)?s?\b|trainee", title, re.I):
        return False
    # Graduate programmes / fresh-grad roles need a degree; the user is an undergraduate.
    if GRAD_RE.search(title) and not re.search(r"student|undergrad|summer|semester", title, re.I):
        return False
    if old_season(title):
        return False
    return True


def is_grad_programme(title):
    """A graduate programme, e.g. 'ETIC, Full stack Developer- Graduate Program' (PwC) or 'Ecommerce GDP' (Henkel)."""
    return bool(GRAD_PROG_RE.search(title)) and not re.search(r"\b(senior|director|head of)\b", title, re.I)


def wanted_title(it):
    """An internship, or a graduate programme at one of the PRIORITY companies."""
    return is_internship(it["title"]) or (it["company"]["num"] in PRIORITY and is_grad_programme(it["title"]))


def fit(it):
    """'ai', 'cs', 'general' or 'grad' if a CS student fits this opening, else None."""
    t = it["title"]
    if EXCLUDE_RE.search(t):
        return None
    if it["source"] == "News" and it["company"]["num"] >= 100 and it["company"]["num"] not in EGYPT_AI:
        return None  # news about big tech is mostly worldwide stories, not openings in Egypt
    if not is_internship(t) and is_grad_programme(t):
        tech = AI_RE.search(t) or CS_RE.search(t) or re.search(r"\betic\b|innovation hub", t, re.I)
        ok = it["company"]["num"] in PRIORITY and tech and not NOT_CS_RE.search(t) and not NOT_AI_RE.search(t)
        return "grad" if ok else None
    if AI_RE.search(t) and not NOT_AI_RE.search(t):
        return "ai"
    if CS_RE.search(t) and not NOT_CS_RE.search(t):
        return "cs"
    if re.sub(r"research(er)?", " ", GENERIC_RE.sub(" ", t), flags=re.I).strip() == "" and AI_RE.search(it.get("tags") or ""):
        return "ai"  # "Research Intern" that the job board files under machine learning
    if it["source"] == "News" or not GENERIC_RE.sub(" ", t).strip():
        # No role named: keep only where CS roles are likely (tech, consulting, banks), not factories / hotels.
        return "general" if it["company"]["kind"] in ("tech", "bigtech", "egypt-tech", "egypt-ai", "consulting", "bank",
                                                      "public", "other-ai") else None
    return None


def safe_url(url, title=""):
    """Only http(s) links reach the page and the email; anything else becomes a web search for the title."""
    url = re.sub(r"\s", "%20", (url or "").strip())
    return url if re.match(r"https?://[^/]", url, re.I) else "https://www.google.com/search?" + urllib.parse.urlencode({"q": title})


def job(company, title, url, source, location="", posted=None, jid=None, note="", remote=False, tags=""):
    title = clean(title)[:300]
    return {"company": company, "title": title, "url": safe_url(url, title), "source": source,
            "location": clean(location)[:200], "posted": posted, "id": jid or url, "note": note,
            "remote": remote or bool(re.search(r"\bremote\b|عن بعد", title + " " + (location or ""), re.I)), "tags": tags}


# What each source returned and what was dropped, so a miss can be seen in self_check.txt.
TALLY = threading.local()
DROPPED = {}


def saw(n):
    TALLY.raw = getattr(TALLY, "raw", 0) + n


def dropped(company, title, why):
    if INTERN_RE.search(title or ""):
        DROPPED[(clean(company), clean(title))] = why


def too_old(posted):
    return posted is not None and (TODAY - posted).days > MAX_AGE_DAYS


# ---------------------------------------------------------------------------
# 1. LinkedIn (public guest job search, no login)
# ---------------------------------------------------------------------------
LI_API = "https://www.linkedin.com/jobs-guest/jobs/api/seeMoreJobPostings/search"
LI_DETAIL = "https://www.linkedin.com/jobs-guest/jobs/api/jobPosting/"


def _parse_linkedin(page):
    out = []
    for card in re.split(r"<li[ >]", page)[1:]:
        m_id = re.search(r"jobPosting:(\d+)", card)
        m_t = re.search(r'class="base-search-card__title"[^>]*>(.*?)</h3>', card, re.S)
        m_c = re.search(r'class="base-search-card__subtitle"[^>]*>(.*?)</h4>', card, re.S)
        if not (m_id and m_t and m_c):
            continue
        m_l = re.search(r'class="job-search-card__location"[^>]*>(.*?)</span>', card, re.S)
        m_d = re.search(r'<time[^>]*datetime="(\d{4}-\d{2}-\d{2})"', card)
        out.append({
            "id": m_id.group(1), "title": clean(m_t.group(1)), "company": clean(m_c.group(1)),
            "location": clean(m_l.group(1)) if m_l else "",
            "posted": date.fromisoformat(m_d.group(1)) if m_d else None,
        })
    return out


def linkedin_search(keywords="", pages=25, period="", location="Egypt", geo="106155005", companies=()):
    """All results pages (10 cards each). LinkedIn pads a search with unrelated jobs after the real matches, so it stops
    after 3 pages in a row without an internship. If LinkedIn blocks half-way, what was already read is kept.
    The guest search ignores its experience and remote filters, so neither is used.
    period r<seconds>: posted within that time, empty=any time."""
    results, ids, dry, start = [], set(), 0, 0
    for _ in range(pages):
        q = {"keywords": keywords, "location": location, "geoId": geo, "start": start}
        if period:
            q["f_TPR"] = period
        if companies:
            q["f_C"] = ",".join(map(str, companies))
        try:
            # LinkedIn answers about half of all requests with 429 whatever the pace; asking again a bit later works.
            cards = _parse_linkedin(fetch(LI_API + "?" + urllib.parse.urlencode(q), retries=8, rest=8))
        except Exception as e:
            if not results:
                raise
            TALLY.partial = f"stopped after {len(results)} results: {e}"
            break
        fresh = [c for c in cards if c["id"] not in ids]
        ids |= {c["id"] for c in fresh}
        results += fresh
        dry = 0 if any(INTERN_RE.search(c["title"]) for c in fresh) else dry + 1
        start += len(cards)
        if not cards or dry >= 3:
            break
    return results


def from_linkedin(cards):
    out = []
    saw(len(cards))
    for c in cards:
        comp = scope_for(c["company"], c["title"])
        if not comp:
            dropped(c["company"], c["title"], "not a CS / AI title")
            continue
        if not wanted_title({"title": c["title"], "company": comp}) or too_old(c["posted"]):
            dropped(c["company"], c["title"], "too old" if too_old(c["posted"]) else "senior / graduate / past season")
            continue
        out.append(job(comp, c["title"], f"https://www.linkedin.com/jobs/view/{c['id']}",
                       "LinkedIn", c["location"], c["posted"], jid="li:" + c["id"]))
    return out


# --- remote internships anywhere in the world: the posting's own text says who may apply
REMOTE_RE = re.compile(r"\bremote(ly)?\b|work from (home|anywhere)|\bwfh\b|\bvirtual internship", re.I)
NOT_REMOTE_RE = re.compile(r"\bhybrid\b|\bon-?\s?site\b|\bin[- ]office\b|in[- ]person|not (a )?remote|no remote|remote sensing", re.I)
FULLY_REMOTE_RE = re.compile(r"(fully|100%|completely|entirely)[ -]remote|remote[- ]first|work from anywhere|"
                             r"(location|work ?(place|mode|type)|job type)\W{1,4}remote", re.I)
_PLACES = (r"(the )?(u\.?s\.?a?\b|united states|america|uk\b|u\.k\.|united kingdom|england|canada|eu\b|e\.u\.|europe|india\b|"
           r"germany|france|spain|italy|netherlands|poland|ireland|australia|singapore|brazil|mexico|latam|latin america|"
           r"philippines|pakistan|bangladesh|nigeria|kenya|south africa|indonesia|vietnam|japan|china|israel|turkey|"
           r"portugal|romania|switzerland|sweden|denmark|norway|finland|belgium|austria|greece|"
           r"(hiring|job|posting|work) (country|location))")
OPEN_RE = re.compile(r"remote.{0,30}world-?wide|world-?wide.{0,30}remote|\b(work from anywhere|anywhere in the world|from anywhere|any country|any location|"
                     r"all countries|regardless of (your )?location|location[- ]independent|globally remote|remote,? global(ly)?|"
                     r"global(ly)? remote|international (applicants|candidates|students) (are )?(welcome|encouraged|accepted)|"
                     r"open to (candidates|applicants|students) (globally|worldwide|from (all over|around|any|across the))|"
                     r"egypt|cairo|mena|middle east|africa|emea)\b", re.I)
CLOSED_RE = re.compile(
    r"(authori[sz]ed|authori[sz]ation|eligible|eligibility|right|permitted|permit) to work (\w+ ){0,3}in " + _PLACES +
    r"|\b(must|should|need to|required to) (\w+ ){0,2}(be |reside|live)( \w+){0,3} (in|within) " + _PLACES +
    r"|\b(based|located|residing|living|resident|residents|enrolled \w+ \w+ \w+) (in|of|within) " + _PLACES + r"( only)?"
    r"|\b(us|u\.s\.|uk|eu|india|canada|europe)[- ](only|based (candidates|applicants|students))"
    r"|remote\W{0,3}(in |within |across |- ?|\()?" + _PLACES +
    r"|(u\.?s\.?|eu|uk|united states|canadian|indian) (citizen|person|national|work authori)"
    r"|(unable|not able|cannot|can't|do not|don't|not) (\w+ ){0,3}(sponsor|provide visa|offer visa)|security clearance"
    r"|(fluent|native|fluency|proficien\w+) (\w+ ){0,3}(german|french|spanish|dutch|italian|portuguese|polish|japanese|mandarin|hindi)",
    re.I)


def remote_verdict(text):
    """'open' (says Egypt, the region or anywhere), 'unstated' (remote, no country named) or why it is out."""
    if not REMOTE_RE.search(text) or (NOT_REMOTE_RE.search(text) and not FULLY_REMOTE_RE.search(text)):
        return "not remote"
    if len(re.findall(r"\b(the|and|to|with|you)\b", text, re.I)) < 8:
        return "not in English"
    if CLOSED_RE.search(text):
        return "limited to another country"
    return "open" if OPEN_RE.search(text) else "unstated"


UNSTATED_NOTE = "remote; the posting doesn't say which countries: check before applying"


def linkedin_remote(state, keywords, pages, period):
    """Remote AI / data / software internships worldwide. Each candidate's posting is read once; the answer is kept."""
    checked = state.setdefault("remote_checked", {})
    cards = linkedin_search(keywords, pages=pages, period=period, location="Worldwide", geo="92000000")
    saw(len(cards))
    out = []
    for c in cards:
        comp = company_for(c["company"]) or other_company(c["company"])
        it = job(comp, c["title"], f"https://www.linkedin.com/jobs/view/{c['id']}", "LinkedIn", c["location"],
                 c["posted"], jid="li:" + c["id"], remote=True)
        if not is_internship(it["title"]) or fit(it) not in ("ai", "cs"):
            continue
        verdict = (checked.get(c["id"]) or [None])[0]
        if not verdict:
            try:
                page = fetch(LI_DETAIL + c["id"], retries=8, rest=8)
            except (RateLimited, OutOfTime) as e:  # not cached, so they are read next time
                TALLY.partial = f"not every posting was read: {e}"
                break
            except Exception as e:
                TALLY.partial = f"some postings could not be read: {e}"
                continue
            m = re.search(r'show-more-less-html__markup[^>]*>(.*?)</div>', page, re.S)
            verdict = remote_verdict(f"{it['title']}. {clean(m.group(1) if m else page)}")
            if verdict == "unstated" and OPEN_RE.search(c["location"]):
                verdict = "open"  # posted for "EMEA", "Middle East" ...
        checked[c["id"]] = [verdict, TODAY.isoformat()]
        if verdict in ("open", "unstated"):
            it["note"] = "" if verdict == "open" else UNSTATED_NOTE
            out.append(it)
        else:
            dropped(c["company"], c["title"], f"remote search: {verdict} ({c['location']})")
    return out


def himalayas(query, **where):
    """himalayas.app public API: remote jobs with the list of countries each one accepts (empty = anywhere)."""
    out, page = [], 1
    while page <= 10:
        data = json.loads(fetch("https://himalayas.app/jobs/api/search?" + urllib.parse.urlencode(
            {"q": query, "page": page, **where})))
        rows = data.get("jobs") or []
        saw(len(rows))
        for j in rows:
            title, places = j.get("title") or "", j.get("locationRestrictions") or []
            if j.get("employmentType") == "Intern" and not INTERN_RE.search(title):
                title += " (Internship)"
            if not is_internship(title) or (places and "Egypt" not in places):
                dropped(j.get("companyName"), title, "Himalayas: not an internship, or not open to Egypt")
                continue
            posted = date.fromtimestamp(int(j["pubDate"])) if j.get("pubDate") else None
            out.append(job(company_for(j.get("companyName")) or other_company(j.get("companyName")), title,
                           j.get("guid") or j.get("applicationLink"), "Himalayas",
                           "Remote (Egypt)" if places == ["Egypt"] else "Remote (Egypt accepted)" if places else "Remote (anywhere)",
                           posted, jid="hm:" + (j.get("guid") or title), remote=True,
                           tags=" ".join((j.get("categories") or []) + (j.get("parentCategories") or [])).replace("-", " ")))
        if not rows or page * 20 >= (data.get("totalCount") or 0):
            break
        page += 1
    return out


# ---------------------------------------------------------------------------
# 2. Wuzzuf
# ---------------------------------------------------------------------------
def wuzzuf_search(query, pages=3):
    out = []
    for p in range(pages):
        url = "https://wuzzuf.net/search/jobs/?" + urllib.parse.urlencode({"q": query, "start": p})
        page = fetch(url)
        n = 0
        # each job: <h2 ...><a href="/jobs/p/...">Title</a></h2> ... <a href="/jobs/careers/...">Company -</a>
        for m in re.finditer(r'<a[^>]+href="(https://wuzzuf\.net)?(/jobs/p/[^"?]+)[^"]*"[^>]*>(.*?)</a>', page, re.S):
            title = clean(m.group(3))
            if not title:
                continue
            rest = page[m.end(): m.end() + 2500]
            mc = re.search(r'href="(?:https://wuzzuf\.net)?/jobs/careers/[^"]*"[^>]*>(.*?)</a>', rest, re.S)
            company = clean(mc.group(1)).rstrip(" -") if mc else ""
            ml = re.search(r'<span[^>]*>([^<]*(?:Cairo|Giza|Egypt|Alexandria)[^<]*)</span>', rest)
            out.append({"path": m.group(2), "title": title, "company": company,
                        "location": clean(ml.group(1)) if ml else ""})
            n += 1
        if n < 5:
            break
        time.sleep(2)
    return out


def from_wuzzuf(rows):
    out = []
    for r in rows:
        comp = company_for(r["company"])
        if comp and is_internship(r["title"]):
            out.append(job(comp, r["title"], "https://wuzzuf.net" + r["path"], "Wuzzuf",
                           r["location"], jid="wz:" + r["path"]))
    return out


# ---------------------------------------------------------------------------
# 3. Company careers pages / applicant systems
# ---------------------------------------------------------------------------
def careers_workable(comp, slug):
    rows, token = [], None
    for _ in range(20):  # 10 jobs per page
        q = {"query": "", "location": [], "department": [], "worktype": [], "remote": []}
        if token:
            q["token"] = token
        data = json.loads(fetch(f"https://apply.workable.com/api/v3/accounts/{slug}/jobs", data=q))
        rows += data.get("results", [])
        token = data.get("nextPage")
        if not token:
            break
    out = []
    for j in rows:
        loc = j.get("location") or {}
        loc_s = ", ".join(filter(None, [loc.get("city"), loc.get("country")]))
        out.append(job(comp, j["title"], f"https://apply.workable.com/{slug}/j/{j['shortcode']}/",
                       "Careers (Workable)", loc_s,
                       date.fromisoformat(j["published"][:10]) if j.get("published") else None,
                       jid="wk:" + j["shortcode"]))
    return out


def _workday_egypt_facet(facets):
    """Workday's own location filter for Egypt: (parameter, [ids]) or None. Facets can be nested in groups."""
    hits = []

    def walk(items, param):
        for f in items or []:
            p = f.get("facetParameter") or param
            if f.get("id") and re.search(r"\begypt\b|\bcairo\b|القاهرة|مصر", f.get("descriptor") or "", re.I):
                hits.append((p, f["id"], f["descriptor"]))
            walk(f.get("values"), p)

    walk(facets, None)
    exact = [h for h in hits if re.fullmatch(r"\s*egypt\s*", h[2], re.I)]
    if exact:
        return exact[0][0], [exact[0][1]]
    by = {}
    for p, i, _ in hits:
        by.setdefault(p, []).append(i)
    return max(by.items(), key=lambda kv: len(kv[1])) if by else None


def careers_workday(comp, url):
    """Every job Workday files under Egypt (the site's own location filter), not a keyword search, so a job named
    'ETIC, Full stack Developer- Graduate Program' or 'Data Science Trainee' can't be missed."""
    m = re.match(r"https://([^/]+)\.(wd\d+)\.myworkdayjobs\.com/(?:[a-z]{2}-[A-Z]{2}/)?([^/?#]+)", url)
    tenant, wd, site = m.group(1), m.group(2), m.group(3)
    api = f"https://{tenant}.{wd}.myworkdayjobs.com/wday/cxs/{tenant}/{site}/jobs"
    base = f"https://{tenant}.{wd}.myworkdayjobs.com/{site}"

    def page(facets, text, offset):
        raw = fetch(api, data={"appliedFacets": facets, "limit": 20, "offset": offset, "searchText": text},
                    headers={"Accept": "application/json"})
        if raw.lstrip()[:1] != "{":
            if "maintenance" in raw.lower():
                raise RuntimeError("Workday is down for its scheduled maintenance (a few hours, usually at weekends)")
            raise RuntimeError("Workday sent a web page instead of job data")
        return json.loads(raw)

    facet = _workday_egypt_facet(page({}, "", 0).get("facets"))
    facets, text = ({facet[0]: facet[1]}, "") if facet else ({}, "intern Egypt")  # no Egypt filter: keyword search
    out, offset, total = [], 0, None
    while offset < 1000:
        data = page(facets, text, offset)
        if total is None:
            total = data.get("total") or 0  # Workday only sends the total with the first page
        posts = data.get("jobPostings") or []
        for j in posts:
            loc = j.get("locationsText", "")
            if facet and not EGYPT_RE.search(loc):
                loc = f"Egypt ({loc})" if loc else "Egypt"  # e.g. "2 Locations": Workday's Egypt filter returned it
            out.append(job(comp, j.get("title", ""), base + j.get("externalPath", ""), "Careers (Workday)", loc,
                           jid="wd:" + j.get("externalPath", "")))
        offset += 20
        if not posts or offset >= total or (not facet and offset >= 60):
            break
    return out


def careers_greenhouse(comp, slug):
    data = json.loads(fetch(f"https://boards-api.greenhouse.io/v1/boards/{slug}/jobs"))
    return [job(comp, j["title"], j["absolute_url"], "Careers (Greenhouse)",
                (j.get("location") or {}).get("name", ""), jid=f"gh:{j['id']}") for j in data.get("jobs", [])]


def careers_lever(comp, slug):
    data = json.loads(fetch(f"https://api.lever.co/v0/postings/{slug}?mode=json"))
    return [job(comp, j["text"], j["hostedUrl"], "Careers (Lever)",
                (j.get("categories") or {}).get("location", ""), jid="lv:" + j["id"]) for j in data]


def careers_smartrecruiters(comp, slug):
    data = json.loads(fetch(f"https://api.smartrecruiters.com/v1/companies/{slug}/postings?limit=100&q=intern"))
    out = []
    for j in data.get("content", []):
        loc = j.get("location") or {}
        out.append(job(comp, j["name"], f"https://jobs.smartrecruiters.com/{slug}/{j['id']}",
                       "Careers (SmartRecruiters)", ", ".join(filter(None, [loc.get("city"), loc.get("country")])),
                       jid=f"sr:{j['id']}"))
    return out


def careers_successfactors(comp, url):
    """SuccessFactors / jobs2web career sites: /search/?q=intern lists jobs as a.jobTitle-link."""
    base = re.match(r"(https://[^/]+)", url).group(1)
    out = []
    for start in range(0, 250, 25):  # every Egypt job, 25 per page
        page = fetch(base + "/search/?" + urllib.parse.urlencode({"q": "", "locationsearch": "Egypt",
                                                                  "startrow": start}))
        rows = re.findall(r'<a[^>]+class="jobTitle-link"[^>]+href="([^"]+)"[^>]*>(.*?)</a>', page, re.S)
        for href, title in rows:
            out.append(job(comp, title, urllib.parse.urljoin(base, html.unescape(href)), "Careers (SuccessFactors)",
                           "Egypt", jid="sf:" + href))
        if len(rows) < 25:
            break
        time.sleep(1)
    return out


def careers_pinpoint(comp, url):
    """Pinpoint HQ career sites publish every posting at /postings.json."""
    out = []
    for j in json.loads(fetch(url))["data"]:
        loc = j.get("location") or {}
        out.append(job(comp, j["title"], j["url"], "Careers (Pinpoint)",
                       ", ".join(filter(None, [loc.get("city"), loc.get("province")])), jid="pp:" + j["id"]))
    return out


def careers_jibe(comp, base):
    """Google Jibe / iCIMS career sites (careers.se.com, pepsicojobs.com): /api/jobs is JSON."""
    out = []
    for page in range(1, 6):
        data = json.loads(fetch(f"{base}/api/jobs?" + urllib.parse.urlencode(
            {"location": "Egypt", "limit": 100, "page": page})))
        for d in (j["data"] for j in data.get("jobs", [])):
            out.append(job(comp, d["title"], f"{base}/jobs/{d['slug']}", "Careers (iCIMS)",
                           d.get("full_location") or d.get("country", ""), jid="jb:" + str(d["req_id"])))
        if page * 100 >= (data.get("totalCount") or 0):
            break
    return out


def careers_deloitte(comp):
    """Deloitte Middle East board (middleeastjobs.deloitte.com). Its Egypt filter can't be driven by a script, so this
    reads every page of the results for 'Egypt', 'Cairo' and 'intern' and keeps the jobs whose title or link says
    Egypt / Cairo (Deloitte puts the location in both). 12 Dec 2026: 41 Egypt jobs, including every job the site's own
    Egypt + Technology & Transformation + Engineering, AI & Data filter showed. (Before: only 'intern', first 30 of 70.)"""
    base = "https://middleeastjobs.deloitte.com/careersME/SearchJobs/?"
    found = {}
    for q in ("Egypt", "Cairo", "intern"):
        off, total = 0, None
        while off < 300:
            page = fetch(base + urllib.parse.urlencode({"search": q, "listFilterMode": 1,
                                                        "pipelineRecordsPerPage": 6, "pipelineOffset": off}))
            if total is None:
                m = re.search(r"(\d+)\s*results", clean(page))
                total = int(m.group(1)) if m else 0
            rows = re.findall(r'<a[^>]+href="([^"]*/PipelineDetail/[^"]+)"[^>]*>(.*?)</a>', page, re.S)
            for href, title in rows:
                title, href = clean(title), html.unescape(href)
                key = href.rstrip("/").split("/")[-1]
                if title and key not in found and not re.match(r"(apply|share|view)\b", title, re.I) \
                        and re.search(r"egypt|cairo", title + " " + href, re.I):
                    found[key] = (title, href)
            off += 6
            if not rows or off >= total:
                break
            time.sleep(1)
    return [job(comp, t, h, "Careers (Deloitte)", "Egypt", jid="dl:" + k) for k, (t, h) in found.items()]


def careers_page(comp, url):
    """Plain careers page: JSON-LD JobPostings, then any link whose text looks like an internship."""
    page = fetch(url)
    out = []
    for block in re.findall(r'<script[^>]+application/ld\+json[^>]*>(.*?)</script>', page, re.S | re.I):
        try:
            data = json.loads(block)
        except ValueError:
            continue
        stack = [data]
        while stack:
            d = stack.pop()
            if isinstance(d, list):
                stack += d
            elif isinstance(d, dict):
                if d.get("@type") == "JobPosting" and d.get("title"):
                    out.append(job(comp, d["title"], d.get("url") or url, "Careers page", jid="ld:" + (d.get("url") or d["title"])))
                stack += [v for v in d.values() if isinstance(v, (dict, list))]
    for m in re.finditer(r'<a[^>]+href="([^"#]+)"[^>]*>(.*?)</a>', page, re.S | re.I):
        text = clean(m.group(2))
        if 4 <= len(text) <= 120 and INTERN_RE.search(text):
            link = urllib.parse.urljoin(url, html.unescape(m.group(1)))
            out.append(job(comp, text, link, "Careers page", jid="pg:" + link))
    # A programme page (e.g. "Summer Internship" page) that says applications are open.
    if re.search(r"(applications?|registration) (are |is )?(now )?open|apply now|سجل الآن|التقديم متاح", clean(page), re.I) \
            and re.search(r"summer intern|internship program", clean(page), re.I):
        out.append(job(comp, f"{comp['name']}: internship programme page says applications are open", url,
                       "Careers page", jid="open:" + url + ":" + str(TODAY.year)))
    return out


def careers_amazon(comp):
    """amazon.jobs has a public JSON search."""
    data = json.loads(fetch("https://www.amazon.jobs/en/search.json?" + urllib.parse.urlencode(
        {"loc_query": "Egypt", "country": "EGY", "base_query": "intern", "result_limit": 100})))
    out = []
    for j in data.get("jobs", []):
        if j.get("country_code") != "EGY":
            continue
        try:
            posted = datetime.strptime(re.sub(r"\s+", " ", j.get("posted_date", "")), "%B %d, %Y").date()
        except ValueError:
            posted = None
        out.append(job(comp, j["title"], "https://www.amazon.jobs" + j["job_path"], "Careers (Amazon)",
                       j.get("normalized_location", "Egypt").replace("EGY", "Egypt"), posted,
                       jid="am:" + str(j.get("id_icims"))))
    return out


def careers_bamboohr(comp, slug):
    data = json.loads(fetch(f"https://{slug}.bamboohr.com/careers/list"))
    out = []
    for j in data.get("result", []):
        loc = j.get("location") or {}
        loc_s = ", ".join(filter(None, [loc.get("city"), loc.get("state")])) or ("Remote" if j.get("isRemote") else "")
        out.append(job(comp, j["jobOpeningName"], f"https://{slug}.bamboohr.com/careers/{j['id']}",
                       "Careers (BambooHR)", loc_s, jid=f"bh:{slug}:{j['id']}"))
    return out


def careers_ashby(comp, slug):
    data = json.loads(fetch(f"https://api.ashbyhq.com/posting-api/job-board/{slug}"))
    out = []
    for j in data.get("jobs", []):
        locs = [j.get("location") or ""] + [x.get("location", "") for x in j.get("secondaryLocations") or []]
        country = ((j.get("address") or {}).get("postalAddress") or {}).get("addressCountry") or ""
        out.append(job(comp, j["title"], j["jobUrl"], "Careers (Ashby)", ", ".join(filter(None, locs + [country])),
                       date.fromisoformat(j["publishedAt"][:10]) if j.get("publishedAt") else None,
                       jid="ab:" + j["id"]))
    return out


def careers_recruitee(comp, slug):
    data = json.loads(fetch(f"https://{slug}.recruitee.com/api/offers/"))
    return [job(comp, j["title"], j["careers_url"], "Careers (Recruitee)",
                j.get("location") or ("Remote" if j.get("remote") else ""),
                date.fromisoformat(j["published_at"][:10]) if j.get("published_at") else None,
                jid=f"rc:{j['id']}") for j in data.get("offers", [])]


def careers_pcsx(comp, host, domain):
    """Eightfold career sites (Microsoft, Ericsson): /api/pcsx/search is JSON. Every job in Egypt, not only the
    ones with 'intern' in them (that search missed e.g. 'AI Architect Trainee'-style titles)."""
    out = []
    while len(out) < 150:
        data = json.loads(fetch(f"https://{host}/api/pcsx/search?" + urllib.parse.urlencode(
            {"domain": domain, "query": "", "location": "Egypt", "start": len(out)}))).get("data") or {}
        positions = data.get("positions") or []
        for j in positions:
            posted = date.fromtimestamp(int(j["postedTs"])) if j.get("postedTs") else None
            out.append(job(comp, j["name"], urllib.parse.urljoin(f"https://{host}", j.get("positionUrl", "")),
                           "Careers (Eightfold)", "; ".join(j.get("locations") or []), posted, jid=f"ef:{j['id']}"))
        if not positions or len(out) >= (data.get("count") or 0):
            break
        time.sleep(3)
    return out


def careers_oracle(comp):
    """Oracle's own Oracle Recruiting Cloud: every job in Egypt (the keyword filter is loose, titles are checked)."""
    api = ("https://eeho.fa.us2.oraclecloud.com/hcmRestApi/resources/latest/recruitingCEJobRequisitions?"
           "onlyData=true&expand=requisitionList&finder=findReqs;siteNumber=CX_45001,keyword=intern,"
           "location=Egypt,limit=100")
    out = []
    for r in json.loads(fetch(api))["items"][0].get("requisitionList", []):
        posted = date.fromisoformat(r["PostedDate"][:10]) if r.get("PostedDate") else None
        out.append(job(comp, r["Title"], f"https://careers.oracle.com/en/sites/jobsearch/job/{r['Id']}",
                       "Careers (Oracle)", r.get("PrimaryLocation", ""), posted, jid="or:" + r["Id"]))
    return out


def careers_sap(comp):
    """jobs.sap.com (rebuilt in 2026; the old SuccessFactors search is gone): the Egypt page lists every SAP job in
    Egypt, 12 per page, inside the page's own data."""
    out, page_no = [], 1
    while page_no <= 20:
        page = fetch("https://jobs.sap.com/en/jobs/?" + urllib.parse.urlencode({"country": "Egypt", "page": page_no}))
        s = page.replace('\\"', '"').replace("\\\\", "\\")
        m = re.search(r'"totalJobs":(\d+)', s)
        if not m:
            raise ValueError("jobs.sap.com changed its page layout: no job count found")
        total, i = int(m.group(1)), s.find('"jobs":[')
        if total == 0:
            break
        if i < 0:
            raise ValueError("jobs.sap.com changed its page layout: no job list found")
        jobs, _ = json.JSONDecoder().raw_decode(s[i + 7:])
        for j in jobs:
            posted = date.fromisoformat(j["displayDate"][:10]) if j.get("displayDate") else None
            out.append(job(comp, j["title"], urllib.parse.urljoin("https://jobs.sap.com", j["url"]), "Careers (SAP)",
                           j.get("locations") or "Egypt", posted, jid="sap:" + str(j["id"])))
        if not jobs or len(out) >= total:
            break
        page_no += 1
        time.sleep(2)
    return out


HE_API = ("https://www.hitachienergy.com/careers/open-jobs/_jcr_content/root/container/content_1/content/grid_0/"
          "joblist.listsearchresults.json")


def careers_hitachienergy(comp):
    """hitachienergy.com/careers/open-jobs, Location = Egypt: every job, 20 per page."""
    out, offset = [], 0
    while offset < 400:
        data = json.loads(fetch(HE_API + "?" + urllib.parse.urlencode({"location": "Egypt", "offset": offset})))
        items = data.get("items") or []
        for j in items:
            posted = date.fromisoformat(j["publicationDate"][:10]) if j.get("publicationDate") else None
            out.append(job(comp, j["title"], j["url"], "Careers (Hitachi Energy)",
                           re.sub(r"\s+", " ", j.get("location") or "Egypt"), posted,
                           jid="he:" + j["url"].rstrip("/").split("/")[-1]))
        offset += len(items)
        if not items or offset >= (data.get("totalNumber") or 0):
            break
        time.sleep(2)
    return out


HENKEL_API = "https://www.henkel.com/ajax/collection/en/2083458-2083458/queryresults/asJson"


def careers_henkel(comp):
    """henkel.com/careers/find-your-job-apply, Locations > Africa & Middle East > Egypt: every job, 20 per page."""
    out, start = [], 0
    while start < 400:
        data = json.loads(fetch(HENKEL_API + "?" + urllib.parse.urlencode(
            {"Africa___Middle_East_878190": "Egypt", "startIndex": start, "loadCount": 20})))
        if (data.get("resultsTotal") or 0) > 300:
            raise ValueError("Henkel's Egypt filter stopped working (the worldwide list came back)")
        rows = data.get("results") or []
        for j in rows:
            out.append(job(comp, j["title"], "https://www.henkel.com" + j["link"], "Careers (Henkel)",
                           j.get("location") or "Egypt", jid="hk:" + str(j["id"])))
        start += len(rows)
        if not rows or start >= (data.get("resultsTotal") or 0):
            break
        time.sleep(1)
    return out


def careers(comp, url):
    if url == "amazon.jobs":
        return careers_amazon(comp)
    if url == "oracle:":
        return careers_oracle(comp)
    if url == "sapjobs:":
        return careers_sap(comp)
    if url == "hitachienergy:":
        return careers_hitachienergy(comp)
    if url == "henkel:":
        return careers_henkel(comp)
    for prefix, fn in (("bamboohr:", careers_bamboohr), ("ashby:", careers_ashby), ("recruitee:", careers_recruitee)):
        if url.startswith(prefix):
            return fn(comp, url[len(prefix):])
    if url.startswith("pcsx:"):
        return careers_pcsx(comp, *url[5:].split("|"))
    if "apply.workable.com/" in url:
        return careers_workable(comp, url.rstrip("/").split("/")[-1])
    if "myworkdayjobs.com" in url:
        return careers_workday(comp, url)
    if "greenhouse.io/" in url:
        return careers_greenhouse(comp, url.rstrip("/").split("/")[-1])
    if "jobs.lever.co/" in url:
        return careers_lever(comp, url.rstrip("/").split("/")[-1])
    if "smartrecruiters.com/" in url:
        return careers_smartrecruiters(comp, url.rstrip("/").split("/")[-1])
    if url.startswith("sf:"):
        return careers_successfactors(comp, url[3:])
    if url.startswith("jibe:"):
        return careers_jibe(comp, url[5:])
    if url == "deloitte:":
        return careers_deloitte(comp)
    if url.endswith("/postings.json"):
        return careers_pinpoint(comp, url)
    return careers_page(comp, url)


def filter_careers(items):
    keep = []
    saw(len(items))
    for it in items:
        if not wanted_title(it) and "programme page" not in it["title"]:
            continue
        if it["location"] and not EGYPT_RE.search(it["location"]):
            dropped(it["company"]["name"], it["title"], f"not in Egypt ({it['location']})")
            continue
        keep.append(it)
    return keep


# ---------------------------------------------------------------------------
# 4. Google News announcements
# ---------------------------------------------------------------------------
def news(comp):
    q = (f'"{comp["search"]}" (internship OR "summer internship" OR "internship program" OR '
         f'"summer training" OR "تدريب صيفي" OR "برنامج تدريب") when:30d')
    url = "https://news.google.com/rss/search?" + urllib.parse.urlencode(
        {"q": q, "hl": "en-EG", "gl": "EG", "ceid": "EG:en"})
    root = ET.fromstring(fetch(url))
    out = []
    saw(sum(1 for _ in root.iter("item")))
    for it in root.iter("item"):
        title = it.findtext("title") or ""
        link = it.findtext("link") or ""
        try:
            posted = parsedate_to_datetime(it.findtext("pubDate")).date()
        except Exception:
            posted = None
        if not comp["match"].search(title) and comp["search"].lower() not in title.lower():
            continue
        if not re.search(r"intern|summer (program|training)|trainee|تدريب|متدرب", title, re.I):
            continue
        if old_season(title) or too_old(posted):
            continue
        out.append(job(comp, title, link, "News", posted=posted, jid="nw:" + title.lower()[:120],
                       note="announcement: open it to find the application form"))
    return out


def workable_board(query, pages=8):
    """jobs.workable.com: every company that hires through Workable, filtered to Egypt."""
    out, token = [], None
    for _ in range(pages):
        q = {"query": query, "location": "Egypt"}
        if token:
            q["pageToken"] = token
        data = json.loads(fetch("https://jobs.workable.com/api/v1/jobs?" + urllib.parse.urlencode(q)))
        for j in data.get("jobs", []):
            loc = j.get("location") or {}
            saw(1)
            if loc.get("countryName") != "Egypt" or not is_internship(j.get("title", "")):
                continue
            comp = scope_for((j.get("company") or {}).get("title", ""), j["title"])
            if comp:
                out.append(job(comp, j["title"], j.get("url") or f"https://jobs.workable.com/view/{j['id']}", "Workable",
                               ", ".join(filter(None, [loc.get("city"), "Egypt"])),
                               date.fromisoformat(j["created"][:10]) if j.get("created") else None,
                               jid="wb:" + j["id"], remote=j.get("workplace") == "remote"))
            else:
                dropped((j.get("company") or {}).get("title"), j["title"], "not a CS / AI title")
        token = data.get("nextPageToken")
        if not token:
            break
        time.sleep(2)
    return out


def news_ai():
    """News of AI / data internship programmes in Egypt at any company (shown under Other companies)."""
    q = ('("AI internship" OR "data science internship" OR "machine learning internship" OR '
         '"تدريب ذكاء اصطناعي" OR "تدريب علم البيانات") Egypt when:14d')
    root = ET.fromstring(fetch("https://news.google.com/rss/search?" + urllib.parse.urlencode(
        {"q": q, "hl": "en-EG", "gl": "EG", "ceid": "EG:en"})))
    out = []
    saw(sum(1 for _ in root.iter("item")))
    for it in root.iter("item"):
        title = it.findtext("title") or ""
        try:
            posted = parsedate_to_datetime(it.findtext("pubDate")).date()
        except Exception:
            posted = None
        if not (AI_RE.search(title) and re.search(r"intern|trainee|تدريب|متدرب", title, re.I)):
            continue
        if not re.search(r"egypt|مصر|cairo|القاهرة", title, re.I) or old_season(title):
            continue
        outlet = title.rsplit(" - ", 1)[-1] if " - " in title else "News"
        out.append(job(other_company("News: " + outlet), title, it.findtext("link") or "", "News", posted=posted,
                       jid="nw:" + title.lower()[:120], note="announcement: open it to find the application form"))
    return out


# ---------------------------------------------------------------------------
# Running all sources
# ---------------------------------------------------------------------------
# Searches across ALL companies in Egypt. The most general come first; the rest catch titles those rank too low.
INTERN_WORDS = '(intern OR internship OR trainee OR "co-op" OR "working student" OR "summer student")'
EGYPT_LINKEDIN = ["intern", "internship", "trainee", "student", INTERN_WORDS, "تدريب", "متدرب",
                  "data analyst intern", "software engineer intern",
                  INTERN_WORDS + ' AND (AI OR "artificial intelligence" OR "machine learning" OR "deep learning" OR NLP OR LLM OR "computer vision")',
                  INTERN_WORDS + ' AND ("data science" OR "data analyst" OR "data engineer" OR "business intelligence")',
                  INTERN_WORDS + ' AND (software OR backend OR developer OR remote)']
COMPANY_WORDS = [INTERN_WORDS]  # searched inside all listed companies at once
REMOTE_LINKEDIN = ["remote AI intern", "remote machine learning intern", "remote data science intern",
                   "remote software engineer intern", "remote data analyst intern", "remote LLM NLP intern",
                   "remote computer vision intern", "remote backend developer intern", "work from anywhere internship AI"]
# Wuzzuf sits behind a Cloudflare browser challenge (HTTP 403 to scripts), so it is not queried.
# LinkedIn carries most of the same postings. wuzzuf_search() is kept in case that changes.
WUZZUF_QUERIES = []


def run_sources(state, full=False, test=False):
    """Two lanes at once: LinkedIn, and everything else. Returns (found, errors, report)."""
    found, errors, report = [], [], []
    fails = state.setdefault("fails", {})  # source -> how many runs in a row it has failed
    DEADLINE[0] = time.monotonic() + MAX_RUN_MINUTES * 60
    started = time.time()

    def attempt(label, fn, later=False):
        """True / False, or None (nothing recorded) if rate limited and it may be tried again later in this run."""
        TALLY.raw, TALLY.partial, TALLY.later = 0, "", later
        TALLY.retries = 0 if fails.get(label, 0) >= 3 else 3  # long-broken source: still tried every run, but only once
        try:
            items = []
            for it in fn():
                if fit(it):
                    items.append(it)
                else:
                    dropped(it["company"]["name"], it["title"], "not a CS / AI title, or an excluded word")
            problem = TALLY.partial
        except Exception as e:  # one broken source must never stop the others
            if later and isinstance(e, RateLimited):
                return None
            items, problem = [], str(e) if isinstance(e, (RateLimited, OutOfTime)) else f"{type(e).__name__}: {e}"
            ok = False
        else:
            ok = True
        found.extend(items)
        if problem:
            fails[label] = fails.get(label, 0) + 1
            again = f" [FAILING: {fails[label]} runs in a row]" if fails[label] >= 3 else ""
            errors.append(f"{label}: {problem}{again}")
        else:
            fails.pop(label, None)
            if label.startswith("LinkedIn"):
                state.setdefault("li_ok", {})[label] = started
        report.append((label, ok, len(items), items[:3] if ok else problem, TALLY.raw))
        return ok

    def since(label):
        """Posted since this search last got through, plus a day; 7 days the first time. Older ones were read before."""
        gap = time.time() - state.setdefault("li_ok", {}).get(label, time.time() - 6 * 86400)
        return f"r{int(min(gap + 86400, 30 * 86400))}"

    pages = 1 if test else 25
    linkedin, other = [], []
    ids = sorted({i for v in LI_IDS.values() for i in v})
    for n in range(0, len(ids), 100):
        for i, word in enumerate(COMPANY_WORDS, 1):
            label = f"LinkedIn companies {n // 100 + 1}.{i}"
            linkedin.append((label, lambda n=n, word=word, label=label: from_linkedin(
                linkedin_search(word, pages, since(label), companies=ids[n:n + 100]))))
    for i, kw in enumerate(EGYPT_LINKEDIN, 1):
        label = f"LinkedIn Egypt {i} '{kw[-60:]}'"
        linkedin.append((label, lambda kw=kw, label=label: from_linkedin(linkedin_search(kw, pages, since(label)))))
    for kw in REMOTE_LINKEDIN:
        label = f"LinkedIn remote '{kw}'"
        linkedin.append((label, lambda kw=kw, label=label: linkedin_remote(state, kw, 1 if test else 4, since(label))))

    for q in ("intern", "internship", "trainee"):
        for where in ({"country": "EG"}, {"worldwide": "true"}):
            other.append((f"Himalayas remote '{q}' {'Egypt' if 'country' in where else 'anywhere'}",
                          lambda q=q, where=where: himalayas(q, **where)))
    for q in ("intern", "internship", "trainee", "summer", "student", "AI intern", "software intern", "data intern", "تدريب"):
        other.append((f"Workable board '{q}'", lambda q=q: workable_board(q, pages=1 if test else 8)))
    other.append(("News: AI / data internships in Egypt", news_ai))
    for q in WUZZUF_QUERIES:
        other.append((f"Wuzzuf '{q}'", lambda q=q: from_wuzzuf(wuzzuf_search(q, pages=1 if test else 4))))
    for comp in ALL_COMPANIES:
        for url in comp["careers"]:
            other.append((f"Careers #{comp['num']} {comp['name']}: {url}",
                          lambda comp=comp, url=url: filter_careers(careers(comp, url))))
    newsy = [c for c in ALL_COMPANIES if c["num"] < 100 or c["num"] in EGYPT_AI]
    cursor = state.get("news_cursor", 0) % len(newsy)
    batch = newsy[:3] if test else newsy if full else (newsy + newsy)[cursor:cursor + NEWS_PER_RUN]
    for comp in batch:
        other.append((f"News #{comp['num']} {comp['name']}", lambda comp=comp: news(comp)))
    if not (full or test):
        state["news_cursor"] = (cursor + NEWS_PER_RUN) % len(newsy)

    def lane(name, jobs):
        # Start where the last run stopped, so a block or the time limit never hides the same searches twice.
        first = next((i for i, (label, _) in enumerate(jobs) if label == state.get("resume", {}).get(name)), 0)
        jobs = jobs[first:] + jobs[:first]
        state.setdefault("resume", {})[name] = None
        blocked, again = 0, []
        for i, (label, fn) in enumerate(jobs):
            if time.monotonic() > DEADLINE[0] or blocked >= 3:
                state["resume"][name] = jobs[i - blocked][0]
                why = "LinkedIn is blocking" if blocked >= 3 else "the run time limit was reached"
                errors.append(f"{name}: {len(jobs) - i} of {len(jobs)} searches not done ({why}); they go first next run")
                break
            ok = attempt(label, fn, later=name != "LinkedIn")
            if ok is None:
                again.append((label, fn))
            blocked = blocked + 1 if name == "LinkedIn" and not ok else 0
        for label, fn in again:  # rate limited earlier: one more full try, now that the site has had a rest
            attempt(label, fn)

    with ThreadPoolExecutor(2) as pool:
        for f in [pool.submit(lane, "LinkedIn", linkedin), pool.submit(lane, "Other sources", other)]:
            f.result()
    return found, errors, report


def write_self_check(report, errors):
    """What each source returned against what was kept, then every internship title that was filtered out."""
    lines = [f"Self-check {datetime.now():%Y-%m-%d %H:%M}", "", f"{'raw':>5} {'kept':>5}  source"]
    lines += [f"{raw:>5} {n:>5}  {label}" + ("" if ok else f"   FAILED: {extra}") for label, ok, n, extra, raw in report]
    lines += ["", "Problems:"] + (errors or ["none"])
    lines += ["", f"Internship titles filtered out ({len(DROPPED)}):"]
    lines += [f"  [{c}] {t}  <- {why}" for (c, t), why in sorted(DROPPED.items(), key=lambda kv: kv[1])]
    CHECK_FILE.write_text("\n".join(lines), "utf-8")
    print("\n".join(lines[2:3 + len(report)]))


def rank(it):
    """AI / agentic / data first, then other CS, then unnamed programmes, then graduate programmes; within each,
    your priority companies first, then AI-track companies; summer first."""
    tier = {"ai": 0, "cs": 1, "general": 2, "grad": 3}.get(fit(it), 2)
    summer = bool(SUMMER_RE.search(it["title"]))
    return (tier, 0 if it["company"]["num"] in PRIORITY else 1, 0 if it["company"]["num"] in AI_FIRST else 1, KIND_RANK.get(it["company"]["kind"], 5),
            0 if summer else 1, -(it["posted"].toordinal() if it["posted"] else 0), it["company"]["num"])


def dedupe(items):
    """Same job from LinkedIn and Wuzzuf (or twice from one source) -> one entry, both links kept."""
    by_key = {}
    for it in items:
        k = title_key(it["company"], it["title"])
        if k in by_key:
            other = by_key[k]
            if it["url"] != other["url"] and it["source"] not in other.get("also", {}):
                other.setdefault("also", {})[it["source"]] = it["url"]
            other.setdefault("ids", {other["id"]}).add(it["id"])
        else:
            it["ids"] = {it["id"]}
            by_key[k] = it
    return list(by_key.values())


def run(show_all=False, open_report=True, full=False):
    state = json.loads(STATE_FILE.read_text("utf-8")) if STATE_FILE.exists() else {}
    seen = set(state.get("seen", []))
    current = state.get("current", {})          # every opening found in the last 14 days, for all_internships.html
    found, errors, report = run_sources(state, full=full)
    # Careers-site links win over LinkedIn copies of the same job (dedupe keeps the first one as main link).
    found.sort(key=lambda it: 0 if it["source"].startswith("Careers") else 1)
    write_self_check(report, errors)
    sites = [(int(m.group(1)), good) for label, good, *_ in report for m in [re.match(r"Careers #(\d+) ", label)] if m]
    careers_ok = {num for num, _ in sites} - {num for num, good in sites if not good}  # every page of the company was read
    # Pinpoint and Workable list every job a company has: anything not there has closed, wherever else it shows.
    complete = {c["num"] for c in ALL_COMPANIES if c["num"] in careers_ok
                and any(u.endswith("/postings.json") or "apply.workable.com/" in u for u in c["careers"])}
    on_site = {title_key(it["company"], it["title"]) for it in found if it["source"].startswith("Careers")}
    # (Posted in the last 10 days: kept anyway, the two sites may word the title differently.)
    found = [it for it in found if it["company"]["num"] not in complete or title_key(it["company"], it["title"]) in on_site
             or (it["posted"] and (TODAY - it["posted"]).days <= 10)]
    items = dedupe(found)

    # Same title again under a new id: a copy while the first one is still open, a new opening once that one is gone.
    # Remote postings that don't say who may apply are listed on the page, but are not worth an alert.
    new = [it for it in items if it["note"] != UNSTATED_NOTE
           and (show_all or not (it["ids"] & seen or title_key(it["company"], it["title"]) in current))]
    for it in items:
        seen |= it["ids"]
        seen.add(title_key(it["company"], it["title"]))
        current[title_key(it["company"], it["title"])] = {
            "company": it["company"]["num"], "company_name": it["company"]["name"], "title": it["title"], "url": it["url"], "source": it["source"],
            "location": it["location"], "posted": it["posted"].isoformat() if it["posted"] else None,
            "note": it["note"], "remote": it["remote"], "tags": it["tags"], "also": it.get("also", {}),
            "first_seen": current.get(title_key(it["company"], it["title"]), {}).get("first_seen", TODAY.isoformat()),
            "last_seen": TODAY.isoformat()}
    # forget openings not seen for 14 days (LinkedIn, where only recent postings are searched: 30), openings that left a careers site
    # that answered this run, and anything that no longer fits (CS only, non-graduate)
    current = {k: v for k, v in current.items()
               if (TODAY - date.fromisoformat(v["last_seen"])).days <= (30 if v["source"] == "LinkedIn" else 14)
               and not (v["company"] in careers_ok and k not in on_site
                        and (v["source"].startswith("Careers") or (v["company"] in complete and not (
                            v["posted"] and (TODAY - date.fromisoformat(v["posted"])).days <= 10))))
               and wanted_title({"title": v["title"], "company": {"num": v["company"]}})
               and fit({"title": v["title"], "source": v["source"], "tags": v.get("tags"),
                        "company": next((c for c in ALL_COMPANIES if c["num"] == v["company"]), None)
                        or other_company(v.get("company_name", ""))})}

    state["remote_checked"] = {k: v for k, v in state.get("remote_checked", {}).items()
                               if (TODAY - date.fromisoformat(v[1])).days <= 60}
    # "unsent": found but not emailed yet. Saved before sending, so a failed email is sent again by the next run.
    new.sort(key=rank)
    unsent = state.get("unsent", []) + [email_row(it) for it in new]
    state.update({"seen": sorted(seen), "current": current, "last_run": datetime.now().isoformat(), "unsent": unsent})
    save_state(state)

    for e in errors:
        log("WARN " + e)
    log(f"{len(new)} NEW internship(s); {len(items)} found this run; {len(current)} open in total; "
        f"{len(errors)} source(s) failed.")
    write_all_report(current, errors, new)
    if unsent and email_new(unsent):
        state["unsent"] = []
        save_state(state)
    if new:
        write_new_report(new, errors)
        for it in new:
            print(f"  NEW [{it['company']['name']}] {it['title']}  ({it['source']})\n      {it['url']}")
    if new and open_report:  # only when there is something new; new ones are on top
        try:
            if hasattr(os, "startfile"):
                os.startfile(ALL_REPORT)
            else:
                import webbrowser
                webbrowser.open(ALL_REPORT.as_uri())
        except Exception as e:
            log(f"WARN could not open the browser: {type(e).__name__}")
    return len(new)


def save_state(state):
    tmp = STATE_FILE.with_suffix(".tmp")  # a crash while writing must not lose the list
    tmp.write_text(json.dumps(state, indent=1, ensure_ascii=False), "utf-8")
    tmp.replace(STATE_FILE)


def email_row(it):
    return {"company": it["company"]["name"], "title": it["title"], "url": it["url"], "source": it["source"],
            "location": it["location"], "posted": it["posted"].isoformat() if it["posted"] else None,
            "fit": fit(it), "remote": it["remote"], "note": it["note"], "also": it.get("also", {})}


def email_new(rows):
    """One plain-text email listing the new openings, from WATCHER_EMAIL to WATCHER_TO (or to itself).
    True when there is nothing left to send. The log is public on GitHub: never write an address into it."""
    addr, password = os.environ.get("WATCHER_EMAIL"), os.environ.get("WATCHER_APP_PASSWORD")
    if not (addr and password):
        log("WARN email skipped: set WATCHER_EMAIL and WATCHER_APP_PASSWORD to get new openings by email.")
        return not os.environ.get("GITHUB_ACTIONS")  # on GitHub nobody sees the page: keep them until email is set up
    lines = [f"- {r['company']}: {r['title']}" + (" [remote]" if r.get("remote") else "") + f"\n  {r['url']}" for r in rows]
    msg = EmailMessage()
    msg["Subject"] = f"Internship watcher: new openings ({len(rows)})"
    msg["From"], msg["To"] = addr.strip(), (os.environ.get("WATCHER_TO") or addr).strip()
    msg.set_content("\n".join(lines) + "\n\n" + json.dumps(rows, indent=1, ensure_ascii=False))
    sent = send_email(msg, addr.strip(), password)
    if sent:
        log(f"Emailed {len(rows)} new opening(s).")
    return sent


def send_email(msg, addr, password):
    try:
        with smtplib.SMTP_SSL("smtp.gmail.com", 465, context=ssl.create_default_context(), timeout=30) as s:
            s.ehlo()
            # AUTH PLAIN only: s.login() retries with AUTH LOGIN after a 535, Gmail hangs up,
            # and the real "bad password" reply is lost behind "Connection unexpectedly closed".
            s.user, s.password = addr, "".join(password.split())  # Google shows App Passwords with spaces
            s.auth("PLAIN", s.auth_plain)
            s.send_message(msg)
        return True
    except smtplib.SMTPAuthenticationError as e:
        log(f"WARN email failed: Gmail refused the login ({e.smtp_code}). WATCHER_APP_PASSWORD must be a 16-letter "
            "App Password from https://myaccount.google.com/apppasswords (needs 2-Step Verification), not your Google password.")
    except (smtplib.SMTPException, OSError) as e:  # a failed email must not lose the run; the reports are written
        log(f"WARN email failed: {type(e).__name__}")  # the message itself can contain the address
    return False


def test_email():
    addr, password = os.environ.get("WATCHER_EMAIL"), os.environ.get("WATCHER_APP_PASSWORD")
    if not (addr and password):
        log("WARN test email: set WATCHER_EMAIL and WATCHER_APP_PASSWORD first.")
        return False
    msg = EmailMessage()
    msg["Subject"] = "Internship watcher: test email"
    msg["From"], msg["To"] = addr.strip(), (os.environ.get("WATCHER_TO") or addr).strip()
    msg.set_content("If you can read this, the watcher can email you new openings.")
    ok = send_email(msg, addr.strip(), password)
    log("Test email sent." if ok else "Test email NOT sent (see the warning above).")
    return ok


def self_test():
    state = {}
    found, errors, report = run_sources(state, test=True)
    ok = sum(1 for r in report if r[1])
    for label, good, n, extra, raw in report:
        if good:
            print(f"OK   {label} -> {raw} results, {n} kept")
            for it in extra:
                print(f"        e.g. [{it['company']['name']}] {it['title']}  {it['url']}")
        else:
            print(f"FAIL {label} -> {extra}")
    print(f"\n{ok}/{len(report)} sources working; {len(dedupe(found))} distinct internships found.")


# ---------------------------------------------------------------------------
# Reports
# ---------------------------------------------------------------------------
STYLE = ("<style>body{font-family:system-ui;max-width:900px;margin:2em auto;padding:0 1em;line-height:1.45}"
         "li{margin:.5em 0}.tag{font-size:.75em;padding:1px 6px;border-radius:8px;background:#e8eefc;margin-left:4px}"
         ".s{background:#fde8c8}.a{background:#d6f5dc}.p{background:#efe3fb}.g{background:#eee}small{color:#555}</style>")


def _li(it, comp):
    tags = ""
    kind = fit(it) if comp is it["company"] else None
    if kind == "ai":
        tags += '<span class="tag a">AI / data</span>'
    elif kind == "grad":
        tags += '<span class="tag g">graduate programme</span>'
    elif TECH_ROLE_RE.search(it["title"]):
        tags += '<span class="tag">CS / data / AI</span>'
    if comp["num"] in PRIORITY:
        tags += '<span class="tag p">priority company</span>'
    if it.get("remote"):
        tags += '<span class="tag p">remote</span>'
    if SUMMER_RE.search(it["title"]):
        tags += '<span class="tag s">summer</span>'
    posted = it["posted"] if isinstance(it["posted"], str) else (it["posted"].isoformat() if it["posted"] else None)
    meta = " · ".join(filter(None, [it["source"], it["location"], f"posted {posted}" if posted else "", it["note"]]))
    also = "".join(f' · <a href="{html.escape(u)}" target="_blank">{html.escape(s)}</a>'
                   for s, u in (it.get("also") or {}).items())
    num = f" (#{comp['num']})" if 0 < comp["num"] < 100 else ""
    return (f'<li><b>{html.escape(comp["name"])}</b>{num}: '
            f'<a href="{html.escape(it["url"])}" target="_blank">{html.escape(it["title"])}</a>{tags}'
            f'<br><small>{html.escape(meta)}{also}</small></li>')


def _errors_html(errors):
    if not errors:
        return ""
    return ("<details><summary>Sources that failed this run</summary><ul>" +
            "".join(f"<li><small>{html.escape(e)}</small></li>" for e in errors) + "</ul></details>")


def _unstated(remote):
    items = [it for it in remote if it["note"] == UNSTATED_NOTE]
    return (f"<details><summary>Remote internships that don't say which countries they accept ({len(items)}; no alerts for "
            f"these)</summary><ul>{''.join(_li(it, it['company']) for it in items)}</ul></details>") if items else ""


def _sections(items):
    kinds = [(it, fit(it)) for it in items]
    remote = [it for it, k in kinds if it.get("remote") and k != "grad"]
    here = [(it, k) for it, k in kinds if not it.get("remote") and k != "grad"]
    egypt_ai = [it for it, k in here if it["company"]["num"] in EGYPT_AI]
    here = [(it, k) for it, k in here if it["company"]["num"] not in EGYPT_AI]
    rest = [it for it, k in here if k != "ai"]
    groups = [("Egyptian AI / ML companies and your picks", egypt_ai),
              ("AI / agentic / data science / ML roles, all other companies", [it for it, k in here if k == "ai"]),
              ("Remote internships: open to Egypt or to anyone", [it for it in remote if it["note"] != UNSTATED_NOTE]),
              ("Fair companies: other CS roles", [it for it in rest if 0 < it["company"]["num"] < 100]),
              ("Big tech and Egyptian tech companies: other CS roles", [it for it in rest if it["company"]["num"] >= 100]),
              ("Other companies in Egypt: software / IT roles", [it for it in rest if not it["company"]["num"]]),
              ("Graduate programmes at your priority companies (CS / tech only; most need a finished degree)",
               [it for it, k in kinds if k == "grad"])]
    return "".join(f"<h2>{name} ({len(g)})</h2><ul>{''.join(_li(it, it['company']) for it in g)}</ul>"
                   for name, g in groups if g) + _unstated(remote) or "<p>Nothing open right now.</p>"


def write_new_report(new, errors):
    rows = _sections(new)
    NEW_REPORT.write_text(
        f"<!doctype html><meta charset='utf-8'><title>New internships</title>{STYLE}"
        f"<h1>{len(new)} new internship opening(s), {datetime.now():%d %b %Y %H:%M}</h1>"
        "<p><small>Only openings you haven't been shown before: CS, data and AI internships in Egypt, "
        "plus remote ones open to people in Egypt. "
        "<a href='all_internships.html'>Everything currently open</a>.</small></p>"
        f"{rows}{_errors_html(errors)}", "utf-8")


def write_all_report(current, errors, new=()):
    by_num = {c["num"]: c for c in ALL_COMPANIES}
    items = []
    for v in current.values():
        if EXCLUDE_RE.search(v.get("title", "")):
            continue  # dropped by a rule added after it was first seen
        it = dict(v)
        it["company"] = by_num.get(v["company"]) or other_company(v.get("company_name", ""))
        it["posted"] = date.fromisoformat(v["posted"]) if v["posted"] else None
        items.append(it)
    items.sort(key=rank)
    rows = _sections(items)
    if new:
        top = (f"<h2 style='color:#b00'>New since last check ({len(new)})</h2>{_sections(new)}"
               "<hr><h2>Everything open</h2>")
    else:
        top = "<p><b>0 new this hour.</b> Everything still open is below.</p>"
    covered = len({it["company"]["num"] for it in items if 0 < it["company"]["num"] < 100})
    ALL_REPORT.write_text(
        f"<!doctype html><meta charset='utf-8'><title>All open internships</title>{STYLE}"
        f"<h1>Internships: check of {datetime.now():%d %b %Y %H:%M}</h1>"
        f"<p><small>Updated {datetime.now():%d %b %Y %H:%M}. {len(items)} opening(s); fair companies with one: {covered} of 89. "
        "An opening drops off 14 days after it was last seen. CS, data and AI roles first.</small></p>"
        f"{top}{rows}{_errors_html(errors)}", "utf-8")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--show-all", action="store_true")
    ap.add_argument("--no-open", action="store_true")
    ap.add_argument("--test", action="store_true")
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--test-email", action="store_true", help="send one test email and exit")
    ap.add_argument("--exclude", default="", help='extra title words to drop, e.g. --exclude "audit,sap"')
    args = ap.parse_args()
    EXCLUDE_KEYWORDS += args.exclude.split(",")
    EXCLUDE_RE = exclude_re(EXCLUDE_KEYWORDS)
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    if args.test_email:
        sys.exit(0 if test_email() else 1)
    if args.test:
        self_test()
        sys.exit(0)
    run(show_all=args.show_all, open_report=not args.no_open, full=args.full)
    sys.exit(0)
