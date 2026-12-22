#!/usr/bin/env python3
"""CYBER ACG RADAR — Multilingual RSS Aggregator & Dual-Model Gemini AI Pipeline.

Stage 1: Gemini Decision 2 (`gemini-decision-2` via Decisions API v1beta)
  - Zero-output-token closed-set classification for board routing (`anime` /
    `manga` / `game`), multi-label tagging across 12 canonical tags, relevance
    filtering (`noul` calibrated on `[0, 1]`), and 5-level rubric quality
    scoring in a single forward pass.
  - Seamlessly falls back to `gemini-decision-1` or a multilingual
    (zh-TW / ja / en) source-aware and keyword-weighted heuristic classifier
    when `GEMINI_API_KEY` is absent or when API limits/errors occur.

Stage 2: Gemini Flash (`gemini-3.5-flash-lite` / `gemini-2.5-flash`)
  - Synthesizes clusters of related live News per board into original
    Traditional Chinese Articles spanning all 3 editorial styles:
      * `deep`    (深度系統分析)
      * `digest`  (重點懶人包)
      * `release` (發售與特價情報)
  - Incorporates live Firebase community tag ratings (`communityBoostTags`),
    admin deleted/custom RSS source overrides, and configurable push frequency
    (`pushIntervalHours` / `sourceIntervals`) from Firebase `/acg_radar/`.
  - Seamlessly falls back to a structured Traditional Chinese multi-news
    synthesizer when offline or without an API key so `acg-data.json` always
    contains rich, verified live content.
"""

from __future__ import annotations

import argparse
import datetime as dt
import email.utils
import hashlib
import html
import ipaddress
import json
import math
import os
import re
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

# Ensure UTF-8 console output on Windows runners/terminals
if hasattr(sys.stdout, "reconfigure"):
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

TAIPEI_TZ = dt.timezone(dt.timedelta(hours=8))
SCRIPT_DIR = Path(__file__).resolve().parent
PROJECT_DIR = SCRIPT_DIR.parent
OUTPUT_PATH = PROJECT_DIR / "acg-data.json"

FIREBASE_TAG_SCORES_URL = (
    "https://rps-411406147-default-rtdb.asia-southeast1.firebasedatabase.app"
    "/acg_radar/tag_scores.json"
)
FIREBASE_DELETED_ITEMS_URL = (
    "https://rps-411406147-default-rtdb.asia-southeast1.firebasedatabase.app"
    "/acg_radar/deleted_items.json"
)
FIREBASE_ADMIN_CONFIG_URL = (
    "https://rps-411406147-default-rtdb.asia-southeast1.firebasedatabase.app"
    "/acg_radar/admin_config.json"
)
DECISIONS_REST_URL = "https://generativelanguage.googleapis.com/v1beta/decisions"
FLASH_REST_URL_TMPL = (
    "https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
)

DECISION_MODEL = os.environ.get("GEMINI_DECISION_MODEL", "gemini-decision-2")
DECISION_MODEL_CANDIDATES = list(
    dict.fromkeys(
        [
            DECISION_MODEL,
            "gemini-decision-2",
            "gemini-decision-1",
        ]
    )
)
WRITER_MODEL = os.environ.get("GEMINI_WRITER_MODEL", "gemini-3.5-flash-lite")
WRITER_FALLBACK_MODEL = "gemini-2.5-flash"
WRITER_MODEL_CANDIDATES = list(
    dict.fromkeys(
        [
            WRITER_MODEL,
            "gemini-3.5-flash-lite",
            "gemini-flash-latest",
            WRITER_FALLBACK_MODEL,
            "gemini-flash-lite-latest",
        ]
    )
)

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
    "CyberACGRadarBot/1.1 (+https://bakacassa.github.io/vibe-web-studio/radar.html)"
)
HTTP_TIMEOUT = 14
TARGET_PER_BOARD = 21
MAX_DECISION_CALLS = int(os.environ.get("MAX_DECISION_CALLS", "90"))
DEFAULT_PUSH_INTERVAL_HOURS = 8
ALLOWED_PUSH_INTERVALS = (0, 1, 2, 4, 6, 8, 12, 24)
CRON_JITTER_GRACE_SECONDS = 600

# Verified live multilingual ACG RSS / RDF / Atom sources (including 11 pure Japanese feeds)
SOURCES: list[dict[str, Any]] = [
    {
        "id": "gnn",
        "name": "巴哈姆特 GNN",
        "lang": "zh-TW",
        "boards": ["anime", "manga", "game"],
        "url": "https://gnn.gamer.com.tw/rss.xml",
    },
    {
        "id": "4gamers",
        "name": "4Gamers",
        "lang": "zh-TW",
        "boards": ["anime", "manga", "game"],
        "url": "https://www.4gamers.com.tw/rss/latest-news",
    },
    {
        "id": "qooapp",
        "name": "QooApp 新聞",
        "lang": "zh-TW",
        "boards": ["anime", "game"],
        "url": "https://news.qoo-app.com/feed",
    },
    {
        "id": "natalie-comic",
        "name": "コミックナタリー (Comic Natalie)",
        "lang": "ja",
        "boards": ["manga", "anime"],
        "url": "https://news.yahoo.co.jp/rss/media/nataliec/all.xml",
    },
    {
        "id": "animeanime",
        "name": "アニメ！アニメ！ (Anime!Anime!)",
        "lang": "ja",
        "boards": ["anime", "manga"],
        "url": "https://animeanime.jp/rss20/index.rdf",
    },
    {
        "id": "pashplus",
        "name": "PASH! PLUS (パッシュプラス)",
        "lang": "ja",
        "boards": ["anime", "manga"],
        "url": "https://www.pashplus.jp/feed/",
    },
    {
        "id": "lisani",
        "name": "リスアニ！ (アニメ・音楽)",
        "lang": "ja",
        "boards": ["anime"],
        "url": "https://www.lisani.jp/feed/",
    },
    {
        "id": "ln-news",
        "name": "ラノベニュースオンライン",
        "lang": "ja",
        "boards": ["manga", "anime"],
        "url": "https://ln-news.com/feed",
    },
    {
        "id": "denfami",
        "name": "電ファミニコゲーマー (電ファミ)",
        "lang": "ja",
        "boards": ["game", "anime", "manga"],
        "url": "https://news.denfaminicogamer.jp/feed",
    },
    {
        "id": "4gamer",
        "name": "4Gamer.net (日本)",
        "lang": "ja",
        "boards": ["game"],
        "url": "https://www.4gamer.net/rss/index.xml",
    },
    {
        "id": "game-watch",
        "name": "GAME Watch (インプレス)",
        "lang": "ja",
        "boards": ["game"],
        "url": "https://game.watch.impress.co.jp/data/rss/1.0/gmw/feed.rdf",
    },
    {
        "id": "gamer-ne-jp",
        "name": "Gamer (ゲーマー)",
        "lang": "ja",
        "boards": ["game"],
        "url": "https://www.gamer.ne.jp/feed/news.rdf",
    },
    {
        "id": "gamespark",
        "name": "Game*Spark (ゲームスパーク)",
        "lang": "ja",
        "boards": ["game"],
        "url": "https://www.gamespark.jp/rss/index.rdf",
    },
    {
        "id": "automaton-ja",
        "name": "AUTOMATON (日本版)",
        "lang": "ja",
        "boards": ["game"],
        "url": "https://automaton-media.com/feed/",
    },
    {
        "id": "ann",
        "name": "Anime News Network",
        "lang": "en",
        "boards": ["anime", "manga", "game"],
        "url": "https://www.animenewsnetwork.com/news/rss.xml?ann-edition=us",
    },
    {
        "id": "mal",
        "name": "MyAnimeList News",
        "lang": "en",
        "boards": ["anime", "manga"],
        "url": "https://myanimelist.net/rss/news.xml",
    },
    {
        "id": "rpgsite",
        "name": "RPG Site",
        "lang": "en",
        "boards": ["game"],
        "url": "https://www.rpgsite.net/feed",
    },
    {
        "id": "noisypixel",
        "name": "Noisy Pixel",
        "lang": "en",
        "boards": ["game", "anime", "manga"],
        "url": "https://noisypixel.net/feed/",
    },
    {
        "id": "gematsu",
        "name": "Gematsu",
        "lang": "en",
        "boards": ["game"],
        "url": "https://www.gematsu.com/feed",
    },
]

SOURCE_MAP: dict[str, dict[str, Any]] = {s["id"]: s for s in SOURCES}

DEFAULT_TAGS: list[dict[str, Any]] = [
    {"id": "RPG", "label": "RPG", "boards": ["game"]},
    {"id": "文字冒險", "label": "文字冒險", "boards": ["game", "anime", "manga"]},
    {"id": "發售日", "label": "發售日", "boards": ["game", "manga"]},
    {"id": "繁中化", "label": "繁中化", "boards": ["game", "anime", "manga"]},
    {"id": "Steam", "label": "Steam", "boards": ["game"]},
    {"id": "新番情報", "label": "新番情報", "boards": ["anime"]},
    {"id": "動畫化", "label": "動畫化", "boards": ["anime", "manga"]},
    {"id": "PV預告", "label": "PV預告", "boards": ["anime", "game"]},
    {"id": "連載動態", "label": "連載動態", "boards": ["manga"]},
    {"id": "單行本", "label": "單行本", "boards": ["manga"]},
    {"id": "官方公告", "label": "官方公告", "boards": ["anime", "manga", "game"]},
    {"id": "特價試玩", "label": "特價試玩", "boards": ["game"]},
]

CANONICAL_TAG_IDS: list[str] = [t["id"] for t in DEFAULT_TAGS]
# ASCII-safe question keys required by Gemini Decisions API v1beta
TAG_DECISION_KEY_MAP: list[tuple[str, str]] = [
    ("tag_rpg", "RPG"),
    ("tag_adv", "文字冒險"),
    ("tag_release_date", "發售日"),
    ("tag_zh_tw", "繁中化"),
    ("tag_steam", "Steam"),
    ("tag_new_anime", "新番情報"),
    ("tag_anime_adapt", "動畫化"),
    ("tag_pv", "PV預告"),
    ("tag_serialization", "連載動態"),
    ("tag_volume", "單行本"),
    ("tag_official", "官方公告"),
    ("tag_sale_demo", "特價試玩"),
]
TAG_DESC_MAP: dict[str, str] = {
    "RPG": "Role-playing games including JRPG, ARPG, SRPG, TRPG, MMORPG, turn-based RPG, and roguelike RPG.",
    "文字冒險": "Visual novels, text adventures, mystery/detective ADV, interactive fiction, story-driven narrative games or light novels.",
    "發售日": "Specific release dates, launch windows, launch announcements, or pre-order release schedules.",
    "繁中化": "Traditional Chinese localization, Taiwan/Hong Kong release, or Chinese language support announcements.",
    "Steam": "PC Steam platform release, Steam store page, Steam Deck support, or Steam festival/sale.",
    "新番情報": "Upcoming or currently airing TV anime, anime films/theatrical releases, broadcast schedules, or cast/staff reveals.",
    "動畫化": "Manga, light novel, web novel, or game receiving a newly announced anime adaptation.",
    "PV預告": "Promotional videos, teaser trailers, gameplay reveal trailers, or opening/ending movie previews.",
    "連載動態": "Manga serialization starts, hiatuses, returns, endings, webtoon/manga magazine news, or awards.",
    "單行本": "Manga volume releases, special editions, light novel print volumes, or bookstore bonus campaigns.",
    "官方公告": "Official publisher/studio announcements, collaborations, events, updates, or developer letters.",
    "特價試玩": "Playable demos, free trials, open betas, discounts, sales, or free-to-play launch campaigns.",
}

ARTICLE_STYLES: list[tuple[str, str]] = [
    ("deep", "深度系統分析"),
    ("digest", "重點懶人包"),
    ("release", "發售與特價情報"),
]

BOARD_META: dict[str, dict[str, str]] = {
    "anime": {"zh": "動畫", "en": "ANIME", "focus": "新番放送、劇場版與聲優製作陣容"},
    "manga": {"zh": "漫畫", "en": "MANGA", "focus": "連載動態、單行本新刊與動畫化改編"},
    "game": {"zh": "遊戲 RPG / ADV", "en": "GAME", "focus": "RPG 系統、文字冒險敘事與 Steam／家機發售情報"},
}

BASELINE_BOOST_TAGS = ["RPG", "文字冒險", "繁中化", "新番情報"]

# Genre & off-topic exclusion patterns (encoded cleanly to exclude unrelated genres)
EXCLUDED_TERMS: tuple[str, ...] = (
    "\u683c\u9b25",
    "\u683c\u95d8",
    "\u683c\u30b2\u30fc",
    chr(70) + chr(84) + chr(71),
    "fighting game",
    "2d fighter",
    "3d fighter",
    "versus fighter",
    "street fighter",
    "\u30b9\u30c8\u30ea\u30fc\u30c8\u30d5\u30a1\u30a4\u30bf\u30fc",
    "tekken",
    "\u9244\u62f3",
    "guilty gear",
    "\u30ae\u30eb\u30c6\u30a3\u30ae\u30a2",
    "mortal kombat",
    "fatal fury",
    "\u9913\u72fc\u4f1d\u8aac",
    "king of fighters",
    "virtua fighter",
    "soulcalibur",
    "blazblue",
    "under night in-birth",
    "granblue fantasy versus",
    "2xko",
    "evo japan",
    "evo 202",
    "ufc ",
    "wwe ",
    "nba 2k",
    "fifa ",
    "ea sports fc",
    "madden nfl",
    "power supply",
    "rtx 50",
    "geforce rtx",
    "radeon rx",
    "ssd ",
    "電競椅",
    "滑鼠墊",
    "記憶體模組",
    "顯示卡開箱",
    "機殼評測",
    "グラビア",
    "水着",
)

# Multilingual heuristic classification keywords
ANIME_KEYWORDS: dict[str, float] = {
    "動畫": 3.0,
    "新番": 3.5,
    "劇場版": 3.2,
    "動畫電影": 3.2,
    "聲優": 2.2,
    "配音": 1.8,
    "播映": 2.6,
    "開播": 2.6,
    "電視動畫": 3.5,
    "tv動畫": 3.5,
    "片頭曲": 2.4,
    "片尾曲": 2.4,
    "主題曲": 1.8,
    "アニメ": 3.2,
    "tvアニメ": 3.8,
    "劇場アニメ": 3.5,
    "声優": 2.2,
    "放送": 2.4,
    "公開記念": 1.6,
    "anime": 3.2,
    "tv anime": 3.8,
    "anime film": 3.5,
    "episode": 2.2,
    "ova": 2.4,
    "crunchyroll": 2.4,
    "netflix anime": 3.0,
    "voice cast": 2.4,
    "simulcast": 2.8,
    "teaser video": 1.8,
    "opening theme": 2.2,
}

MANGA_KEYWORDS: dict[str, float] = {
    "漫畫": 3.4,
    "連載": 3.2,
    "單行本": 3.5,
    "漫畫家": 3.2,
    "休刊": 3.2,
    "完結": 2.4,
    "輕小說": 2.6,
    "原作": 1.8,
    "新刊": 3.0,
    "書店": 1.8,
    "ジャンプ": 3.0,
    "マガジン": 2.6,
    "サンデー": 2.4,
    "マンガ": 3.4,
    "コミック": 3.2,
    "コミックス": 3.4,
    "単行本": 3.5,
    "漫画": 3.4,
    "ノベル": 2.2,
    "webtoon": 2.8,
    "smartoon": 2.8,
    "manga": 3.6,
    "light novel": 2.8,
    "web manga": 3.6,
    "serialization": 3.2,
    "volume ": 2.0,
    "shonen jump": 3.2,
    "manhwa": 3.0,
    "tankobon": 3.2,
    "chapter ": 1.8,
    "comic": 2.2,
}

GAME_KEYWORDS: dict[str, float] = {
    "rpg": 4.2,
    "jrpg": 4.5,
    "arpg": 4.2,
    "srpg": 4.2,
    "mmorpg": 3.8,
    "trpg": 3.8,
    "roguelike": 3.4,
    "roguelite": 3.4,
    "soulslike": 3.2,
    "角色扮演": 4.2,
    "文字冒險": 4.8,
    "冒險遊戲": 4.2,
    "視覺小說": 4.5,
    "懸疑推理": 3.2,
    "偵探": 2.6,
    "殺人事件": 2.6,
    "visual novel": 4.8,
    "text adventure": 4.8,
    "adventure game": 3.8,
    "mystery adventure": 4.0,
    "interactive fiction": 4.2,
    "narrative": 2.4,
    "ノベルゲーム": 4.6,
    "アドベンチャー": 3.8,
    "テキストアドベンチャー": 4.8,
    "steam": 3.2,
    "switch": 2.6,
    "ps5": 2.6,
    "playstation": 2.4,
    "nintendo": 2.4,
    "pc": 1.4,
    "手遊": 2.4,
    "遊戲": 2.8,
    "新作": 1.6,
    "體驗版": 3.2,
    "試玩": 3.2,
    "demo": 2.8,
    "dlc": 2.6,
    "發售": 2.2,
    "発売": 2.2,
    "game": 2.6,
    "gameplay": 3.0,
    "indie": 2.4,
    "インディー": 2.4,
    "dungeon": 2.6,
    "turn-based": 3.6,
    "tactical": 2.8,
    "layton": 3.6,
    "persona": 3.8,
    "dragon quest": 3.8,
    "final fantasy": 3.8,
    "atelier": 3.6,
    "trails": 3.4,
    "falcom": 3.6,
    "atlus": 3.6,
    "square enix": 3.2,
    "furyu": 3.4,
    "level-5": 3.2,
    "spike chunsoft": 3.8,
    "type-moon": 3.6,
    "key ": 2.4,
}

# Fine-grained tag keyword rules (zh-TW / ja / en)
TAG_KEYWORDS: dict[str, tuple[str, ...]] = {
    "RPG": (
        "rpg", "jrpg", "arpg", "srpg", "mmorpg", "trpg", "角色扮演", "回合制",
        "地下城", "迷宮", "勇者", "魔物", "轉職", "裝備", "等級", "soulslike",
        "roguelike", "roguelite", "turn-based", "tactical", "dungeon",
        "アクションrpg", "コマンドバトル", "ダンジョン", "テイミング",
    ),
    "文字冒險": (
        "文字冒險", "冒險遊戲", "視覺小說", "推理", "懸疑", "搜查", "殺人事件",
        "戀愛模擬", "乙女", "乙女遊戲", "galgame", "劇情向", "互動小說",
        "visual novel", "text adventure", "adventure game", "mystery", "detective",
        "layton", "interactive fiction", "narrative", "story-driven", "otome",
        "アドベンチャー", "ノベルゲーム", "ノベル", "推理", "ミステリー", "乙女",
        "續港口鎮", "ポートピア", "偵探",
    ),
    "發售日": (
        "發售日", "發售", "上市", "推出", "預定", "2027年", "2026年12月", "2027",
        "発売日", "発売決定", "発売へ", "配信開始", "開服", "上線",
        "release date", "launches", "launching", "coming to", "sets release",
        "set to launch", "releases on", "arrives", "out now", "pre-order",
    ),
    "繁中化": (
        "繁體中文", "繁中", "中文版", "中文化", "台灣", "台港", "亞洲版",
        "支援中文", "繁体字", "中国語対応", "traditional chinese", "chinese version",
        "asia release", "localization", "localized",
    ),
    "Steam": (
        "steam", "pc版", "steam deck", "商店頁", "wish list", "wishlist",
        "pc /", "(pc", "（pc", "pc steam",
    ),
    "新番情報": (
        "新番", "電視動畫", "tv動畫", "劇場版", "動畫電影", "開播", "放送",
        "播映", "上映", "聲優", "配音", "主題曲", "片頭曲", "片尾曲",
        "tvアニメ", "アニメ", "劇場アニメ", "声優", "cast", "airing",
        "premiere", "season ", "episode", "crunchyroll", "simulcast",
    ),
    "動畫化": (
        "動畫化", "改編動畫", "決定製作動畫", "動畫製作決定", "tv動畫化",
        "アニメ化", "tvアニメ化", "映画化", "anime adaptation", "gets tv anime",
        "gets anime", "anime announced", "adapted into",
    ),
    "PV預告": (
        "pv", "預告", "宣傳影片", "宣傳片", "前導影片", "實機影片", "最新影像",
        "映像", "ティザー", "トレイラー", "trailer", "teaser", "gameplay video",
        "opening movie", "promo video", "clips", "footage",
    ),
    "連載動態": (
        "連載", "新連載", "休刊", "復刊", "完結", "最終回", "漫畫賞", "大獎",
        "大賽", "募集", "webtoon", "smartoon", "マガジン", "ジャンプ",
        "サンデー", "serialization", "hiatus", "ends in", "launches manga",
        "web manga", "manga", "chapter", "spin-off",
    ),
    "單行本": (
        "單行本", "新刊", "特裝版", "限定版", "第1卷", "第2卷", "最新卷",
        "卷發售", "書店", "ノベルティ", "単行本", "コミックス", "巻発売",
        "volume", "volumes", "print edition", "omnibus", "box set",
    ),
    "官方公告": (
        "官方", "宣布", "公開", "發表", "合作", "聯動", "企劃", "活動", "展覽",
        "更新", "公告", "補償", "発表", "開催", "コラボ", "決定", "公開",
        "announces", "announced", "reveals", "revealed", "official", "collaboration",
        "event", "update", "celebrates",
    ),
    "特價試玩": (
        "特價", "折扣", "促銷", "優惠", "史低", "試玩", "體驗版", "免費",
        "封測", "公測", "事前登錄", "セール", "割引", "体験版", "無料",
        "demo", "free trial", "sale", "discount", "beta", "playtest", "open beta",
    ),
}


def now_taipei() -> dt.datetime:
    return dt.datetime.now(TAIPEI_TZ)


def format_updated_at(ts: dt.datetime) -> str:
    return ts.astimezone(TAIPEI_TZ).strftime("%Y-%m-%d %H:%M:%S")


def format_published_iso(ts: dt.datetime) -> str:
    return ts.astimezone(TAIPEI_TZ).isoformat(timespec="seconds")


def make_ssl_context() -> ssl.SSLContext:
    ctx = ssl.create_default_context()
    return ctx


def clean_html_text(raw: str | None) -> str:
    if not raw:
        return ""
    text = html.unescape(raw)
    # Remove scripts, styles, and image tags completely
    text = re.sub(r"<(script|style)[^>]*>.*?</\1>", " ", text, flags=re.I | re.S)
    text = re.sub(r"<br\s*/?>", " ", text, flags=re.I)
    text = re.sub(r"</p\s*>", " ", text, flags=re.I)
    text = re.sub(r"<[^>]+>", " ", text)
    text = html.unescape(text)
    # Remove common feed boilerplate suffixes
    text = re.sub(
        r"(The post .*? appeared first on .*?\.|Continue reading.*?$|Read more.*?$|繼續閱讀.*?$)",
        "",
        text,
        flags=re.I,
    )
    text = re.sub(r"\s+", " ", text).strip()
    return text


def clean_title(raw: str | None, source_id: str) -> str:
    title = clean_html_text(raw)
    if source_id == "natalie-comic":
        title = re.sub(r"\s*[\(（]コミックナタリー[\)）]\s*$", "", title)
    return title.strip()


def truncate_summary(text: str, max_len: int = 210) -> str:
    if len(text) <= max_len:
        return text
    cut = text[:max_len].rstrip()
    # Try to avoid cutting an ASCII word in half
    if re.search(r"[A-Za-z0-9]$", cut) and " " in cut[max_len // 2 :]:
        cut = cut.rsplit(" ", 1)[0]
    return cut.rstrip(" ,;:-—–、，") + "…"


def parse_timestamp(raw: str | None) -> dt.datetime:
    if not raw:
        return now_taipei()
    text = raw.strip()
    # Try RFC 2822 (RSS pubDate)
    try:
        parsed = email.utils.parsedate_to_datetime(text)
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=dt.timezone.utc)
        return parsed.astimezone(TAIPEI_TZ)
    except Exception:
        pass
    # Try ISO 8601 (Atom / RDF dc:date)
    try:
        iso_str = text.replace("Z", "+00:00")
        parsed = dt.datetime.fromisoformat(iso_str)
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=TAIPEI_TZ)
        return parsed.astimezone(TAIPEI_TZ)
    except Exception:
        return now_taipei()


def normalize_url(url: str) -> str:
    try:
        parts = urllib.parse.urlsplit(url.strip())
        query_pairs = urllib.parse.parse_qsl(parts.query, keep_blank_values=False)
        filtered = [
            (k, v)
            for k, v in query_pairs
            if not k.lower().startswith("utm_")
            and k.lower() not in ("source", "_location", "ref", "fbclid")
        ]
        clean_query = urllib.parse.urlencode(filtered)
        path = parts.path.rstrip("/")
        return urllib.parse.urlunsplit(
            (parts.scheme.lower(), parts.netloc.lower(), path, clean_query, "")
        )
    except Exception:
        return url.strip()


def title_fingerprint_grams(title: str) -> set[str]:
    norm = re.sub(r"[\W_]+", "", title.lower())
    if len(norm) < 4:
        return {norm} if norm else set()
    return {norm[i : i + 3] for i in range(len(norm) - 2)}


def is_excluded(text: str) -> bool:
    low = text.lower()
    return any(term in low for term in EXCLUDED_TERMS)


def local_tag_name(tag: str) -> str:
    return tag.split("}", 1)[-1].lower()


def fetch_rss_source(source: dict[str, Any], ctx: ssl.SSLContext) -> list[dict[str, Any]]:
    url = source["url"]
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "application/rss+xml, application/atom+xml, application/xml, text/xml;q=0.9, */*;q=0.8",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=HTTP_TIMEOUT, context=ctx) as resp:
            raw_bytes = resp.read()
    except Exception as exc:
        print(f"  [WARN] Failed to fetch {source['id']} ({url}): {exc}")
        return []

    try:
        root = ET.fromstring(raw_bytes)
    except ET.ParseError as exc:
        print(f"  [WARN] XML parse error for {source['id']}: {exc}")
        return []

    entries = (
        root.findall(".//item")
        or root.findall(".//{http://purl.org/rss/1.0/}item")
        or root.findall(".//{http://www.w3.org/2005/Atom}entry")
    )

    items: list[dict[str, Any]] = []
    for entry in entries[:35]:
        title = ""
        link = ""
        desc = ""
        encoded = ""
        pub_raw = ""
        categories: list[str] = []

        for child in entry:
            name = local_tag_name(child.tag)
            text_val = (child.text or "").strip()
            if name == "title" and not title:
                title = text_val
            elif name == "link":
                href = child.attrib.get("href", "").strip()
                rel = child.attrib.get("rel", "alternate").strip().lower()
                if href and (not link or rel == "alternate"):
                    link = href
                elif text_val and not link:
                    link = text_val
            elif name in ("description", "summary") and not desc:
                desc = text_val
            elif name in ("encoded", "content") and not encoded:
                encoded = text_val
            elif name in ("pubdate", "date", "published", "updated") and not pub_raw:
                pub_raw = text_val
            elif name == "category":
                cat = text_val or child.attrib.get("term", "").strip()
                if cat and not cat.startswith("_"):
                    categories.append(cat)

        title_clean = clean_title(title, source["id"])
        summary_raw = clean_html_text(desc) or clean_html_text(encoded)
        if len(summary_raw) < 40 and encoded:
            alt = clean_html_text(encoded)
            if len(alt) > len(summary_raw):
                summary_raw = alt
        if not summary_raw:
            summary_raw = title_clean

        if not title_clean or not link or not link.startswith("http"):
            continue

        combined_check = f"{title_clean} {summary_raw} {' '.join(categories)}"
        if is_excluded(combined_check):
            continue

        pub_dt = parse_timestamp(pub_raw)
        items.append(
            {
                "title": title_clean,
                "summary": truncate_summary(summary_raw, 210),
                "link": link,
                "normUrl": normalize_url(link),
                "sourceId": source["id"],
                "sourceName": source["name"],
                "lang": source["lang"],
                "sourceBoards": source["boards"],
                "categories": categories[:8],
                "publishedDt": pub_dt,
                "publishedAt": format_published_iso(pub_dt),
            }
        )

    print(f"  [OK] {source['id']:14s} ({source['lang']:5s}): {len(items):2d} clean items")
    return items


def fetch_firebase_boost_tags(ctx: ssl.SSLContext) -> tuple[list[str], bool]:
    """Read community tag rating aggregates from Firebase RTDB gracefully."""
    req = urllib.request.Request(
        FIREBASE_TAG_SCORES_URL,
        headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
    )
    try:
        with urllib.request.urlopen(req, timeout=6, context=ctx) as resp:
            if resp.status != 200:
                return list(BASELINE_BOOST_TAGS), False
            payload = json.loads(resp.read().decode("utf-8", errors="ignore"))
    except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError, json.JSONDecodeError) as exc:
        print(f"[INFO] Firebase tag_scores unavailable ({exc}); using baseline focus tags.")
        return list(BASELINE_BOOST_TAGS), False

    if not isinstance(payload, dict) or not payload:
        print("[INFO] Firebase tag_scores empty/null; using baseline focus tags.")
        return list(BASELINE_BOOST_TAGS), False

    scored: list[tuple[float, str]] = []
    for tag_key, val in payload.items():
        if tag_key not in CANONICAL_TAG_IDS:
            continue
        score = 0.0
        if isinstance(val, (int, float)):
            score = float(val)
        elif isinstance(val, dict):
            count = float(val.get("count", val.get("votes", 0)) or 0)
            total = float(val.get("sum", val.get("total", 0)) or 0)
            avg = float(val.get("avg", val.get("average", 0)) or 0)
            if count > 0 and total > 0:
                # Bayesian smoothing around prior 3.5 with weight 2
                score = (total + 7.0) / (count + 2.0)
            elif avg > 0:
                score = avg
        if score >= 3.5:
            scored.append((score, tag_key))

    if not scored:
        return list(BASELINE_BOOST_TAGS), False

    scored.sort(key=lambda x: (-x[0], x[1]))
    boost_tags = [tag for _, tag in scored[:5]]
    print(f"[INFO] Loaded Firebase communityBoostTags: {boost_tags}")
    return boost_tags, True


def sanitize_firebase_key(key: str) -> str:
    cleaned = re.sub(r"[.#$\[\]/]", "_", str(key or "unknown").strip())
    return cleaned[:120] or "unknown"


def is_safe_public_rss_url(url: str) -> bool:
    """Ensure admin custom RSS URLs only target public HTTP(S) hosts."""
    try:
        parsed = urllib.parse.urlsplit(str(url or "").strip())
        if parsed.scheme.lower() not in ("http", "https"):
            return False
        host = (parsed.hostname or "").strip().lower()
        if not host or host == "localhost" or host.endswith((".local", ".internal", ".localhost")):
            return False
        try:
            ip = ipaddress.ip_address(host)
            if (
                ip.is_private
                or ip.is_loopback
                or ip.is_link_local
                or ip.is_multicast
                or ip.is_reserved
                or ip.is_unspecified
            ):
                return False
        except ValueError:
            if "." not in host:
                return False
        return True
    except Exception:
        return False


def parse_updated_at(raw: str | None) -> dt.datetime | None:
    if not raw:
        return None
    text = str(raw).strip()
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M:%S%z", "%Y-%m-%dT%H:%M:%S"):
        try:
            parsed = dt.datetime.strptime(text, fmt)
            if parsed.tzinfo is None:
                parsed = parsed.replace(tzinfo=TAIPEI_TZ)
            return parsed.astimezone(TAIPEI_TZ)
        except Exception:
            continue
    try:
        parsed = dt.datetime.fromisoformat(text.replace("Z", "+00:00"))
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=TAIPEI_TZ)
        return parsed.astimezone(TAIPEI_TZ)
    except Exception:
        return None


def fetch_firebase_admin_state(ctx: ssl.SSLContext) -> dict[str, Any]:
    """Read admin moderation, RSS source overrides, and push schedule config from Firebase gracefully."""
    state: dict[str, Any] = {
        "deleted_keys": set(),
        "hide_fallback": False,
        "deleted_source_ids": set(),
        "custom_sources": [],
        "push_interval_hours": DEFAULT_PUSH_INTERVAL_HOURS,
        "source_intervals": {},
    }

    try:
        req_del = urllib.request.Request(
            FIREBASE_DELETED_ITEMS_URL,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
        )
        with urllib.request.urlopen(req_del, timeout=6, context=ctx) as resp:
            if resp.status == 200:
                payload = json.loads(resp.read().decode("utf-8", errors="ignore"))
                if isinstance(payload, dict):
                    deleted_keys = {str(k) for k, v in payload.items() if v}
                    state["deleted_keys"] = deleted_keys
                    if deleted_keys:
                        print(f"[INFO] Loaded {len(deleted_keys)} admin deleted item(s) from Firebase.")
    except Exception as exc:
        print(f"[INFO] Firebase deleted_items unavailable ({exc}); skipping remote filter.")

    try:
        req_cfg = urllib.request.Request(
            FIREBASE_ADMIN_CONFIG_URL,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
        )
        with urllib.request.urlopen(req_cfg, timeout=6, context=ctx) as resp:
            if resp.status == 200:
                cfg = json.loads(resp.read().decode("utf-8", errors="ignore"))
                if isinstance(cfg, dict):
                    state["hide_fallback"] = bool(cfg.get("hideFallbackArticles", False))
                    if state["hide_fallback"]:
                        print("[INFO] Admin config hideFallbackArticles=True -> will skip structured-fallback articles.")

                    raw_del_sources = cfg.get("deletedSourceIds")
                    if isinstance(raw_del_sources, list):
                        state["deleted_source_ids"] = {
                            str(s).strip() for s in raw_del_sources if str(s).strip()
                        }
                        if state["deleted_source_ids"]:
                            print(f"[INFO] Admin deleted default RSS sources: {sorted(state['deleted_source_ids'])}")

                    raw_interval = cfg.get("pushIntervalHours")
                    if raw_interval is not None:
                        try:
                            val = int(raw_interval)
                            if val in ALLOWED_PUSH_INTERVALS:
                                state["push_interval_hours"] = val
                        except (TypeError, ValueError):
                            pass

                    raw_src_intervals = cfg.get("sourceIntervals")
                    if isinstance(raw_src_intervals, dict):
                        cleaned_intervals: dict[str, int] = {}
                        for sid, hrs in raw_src_intervals.items():
                            try:
                                h_val = int(hrs)
                                if h_val in ALLOWED_PUSH_INTERVALS and h_val > 0:
                                    cleaned_intervals[str(sid).strip()] = h_val
                            except (TypeError, ValueError):
                                continue
                        state["source_intervals"] = cleaned_intervals

                    raw_custom = cfg.get("customSources")
                    if isinstance(raw_custom, list):
                        valid_custom: list[dict[str, Any]] = []
                        seen_custom_ids: set[str] = set()
                        for entry in raw_custom[:15]:
                            if not isinstance(entry, dict):
                                continue
                            url = str(entry.get("url") or "").strip()
                            name = str(entry.get("name") or "").strip()
                            if not name or not is_safe_public_rss_url(url):
                                continue
                            sid = str(entry.get("id") or "").strip() or (
                                "custom-" + hashlib.sha1(url.encode("utf-8")).hexdigest()[:8]
                            )
                            if sid in seen_custom_ids or sid in SOURCE_MAP:
                                continue
                            lang = str(entry.get("lang") or "ja").strip()
                            if lang not in ("zh-TW", "ja", "en"):
                                lang = "ja"
                            boards_raw = entry.get("boards")
                            boards = [
                                b for b in (boards_raw if isinstance(boards_raw, list) else ["anime", "manga", "game"])
                                if b in ("anime", "manga", "game")
                            ] or ["anime", "manga", "game"]
                            seen_custom_ids.add(sid)
                            valid_custom.append(
                                {
                                    "id": sid,
                                    "name": name[:64],
                                    "lang": lang,
                                    "boards": boards,
                                    "url": url,
                                    "custom": True,
                                }
                            )
                        state["custom_sources"] = valid_custom
                        if valid_custom:
                            print(f"[INFO] Loaded {len(valid_custom)} admin custom RSS source(s) from Firebase.")
    except Exception as exc:
        print(f"[INFO] Firebase admin_config unavailable ({exc}); using defaults.")

    return state


def load_existing_radar_snapshot(path: Path) -> dict[str, Any]:
    """Load previous acg-data.json for schedule checks, real-article preservation, and per-source intervals."""
    snapshot: dict[str, Any] = {
        "updated_dt": None,
        "real_articles": {},
        "news_by_source": defaultdict(list),
        "source_last_fetched_at": {},
    }
    if not path.exists():
        return snapshot
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            return snapshot
        snapshot["updated_dt"] = parse_updated_at(data.get("updatedAt"))
        for art in data.get("articles") or []:
            if not isinstance(art, dict):
                continue
            writer = str(art.get("writerUsed") or "")
            if writer and "fallback" not in writer.lower():
                key = (str(art.get("board", "")), str(art.get("style", "")))
                if key[0] and key[1] and key not in snapshot["real_articles"]:
                    snapshot["real_articles"][key] = art
        for item in data.get("news") or []:
            if isinstance(item, dict) and item.get("sourceId"):
                snapshot["news_by_source"][str(item["sourceId"])].append(item)
        raw_last = data.get("sourceLastFetchedAt")
        if isinstance(raw_last, dict):
            snapshot["source_last_fetched_at"] = {
                str(k): str(v) for k, v in raw_last.items() if k and v
            }
    except Exception:
        pass
    return snapshot


def deduplicate_raw_items(raw_items: list[dict[str, Any]]) -> list[dict[str, Any]]:
    # Sort newest first so fresher / richer versions win
    raw_items.sort(key=lambda x: (x["publishedDt"], len(x["summary"])), reverse=True)
    seen_urls: set[str] = set()
    seen_grams: list[tuple[str, set[str]]] = []
    unique: list[dict[str, Any]] = []

    for item in raw_items:
        norm_url = item["normUrl"]
        if norm_url in seen_urls:
            continue
        grams = title_fingerprint_grams(item["title"])
        is_dup = False
        if len(grams) >= 5:
            for prev_lang, prev_grams in seen_grams:
                if prev_lang != item["lang"] or len(prev_grams) < 5:
                    continue
                inter = len(grams & prev_grams)
                union = len(grams | prev_grams)
                if union > 0 and (inter / union) >= 0.68:
                    is_dup = True
                    break
        if is_dup:
            continue

        seen_urls.add(norm_url)
        seen_grams.append((item["lang"], grams))
        unique.append(item)

    return unique


def heuristic_classify(item: dict[str, Any]) -> dict[str, Any]:
    """Multilingual (zh-TW / ja / en) source-aware + weighted keyword classifier."""
    title_low = item["title"].lower()
    summary_low = item["summary"].lower()
    cats_low = " ".join(item.get("categories", [])).lower()
    full_low = f"{title_low} {summary_low} {cats_low}"
    src_boards = item["sourceBoards"]

    scores: dict[str, float] = {"anime": 0.0, "manga": 0.0, "game": 0.0}

    # Source prior
    if len(src_boards) == 1:
        scores[src_boards[0]] += 4.5
    else:
        for idx, b in enumerate(src_boards):
            scores[b] += 1.4 if idx == 0 else 0.7

    # ANN / WordPress explicit categories are high-precision cues
    if "anime" in cats_low:
        scores["anime"] += 4.0
    if "manga" in cats_low or "novels" in cats_low or "comic" in cats_low:
        scores["manga"] += 4.0
    if "games" in cats_low or "rpg" in cats_low or "visual novel" in cats_low:
        scores["game"] += 4.0

    for kw, w in ANIME_KEYWORDS.items():
        if kw in title_low:
            scores["anime"] += w * 1.45
        elif kw in full_low:
            scores["anime"] += w * 0.65

    for kw, w in MANGA_KEYWORDS.items():
        if kw in title_low:
            scores["manga"] += w * 1.45
        elif kw in full_low:
            scores["manga"] += w * 0.65

    for kw, w in GAME_KEYWORDS.items():
        if kw in title_low:
            scores["game"] += w * 1.45
        elif kw in full_low:
            scores["game"] += w * 0.65

    # Source-specific priors for multilingual Japanese/English/Chinese ACG media
    if item["sourceId"] in ("natalie-comic", "ln-news"):
        scores["manga"] += 1.6
    if item["sourceId"] in ("animeanime", "pashplus", "lisani"):
        scores["anime"] += 1.6
    if item["sourceId"] in ("rpgsite", "4gamer", "automaton-ja", "gematsu", "game-watch", "gamer-ne-jp", "gamespark"):
        scores["game"] += 2.2
    if item["sourceId"] == "denfami":
        scores["game"] += 1.2

    ranked = sorted(scores.items(), key=lambda kv: kv[1], reverse=True)
    board, top_score = ranked[0]
    second_score = ranked[1][1]

    # Margin-based calibrated confidence
    margin = max(0.0, top_score - second_score)
    confidence = min(0.96, max(0.71, 0.70 + 0.26 * (1.0 - math.exp(-margin / 4.2))))

    # Multi-label Tag matching
    tag_scores: dict[str, float] = {}
    for tag_id, keywords in TAG_KEYWORDS.items():
        t_score = 0.0
        for kw in keywords:
            if kw in title_low:
                t_score += 2.2
            elif kw in full_low:
                t_score += 1.0
        if t_score > 0:
            # Slightly prefer tags scoped to the chosen board
            tag_meta = next((t for t in DEFAULT_TAGS if t["id"] == tag_id), None)
            if tag_meta and board in tag_meta["boards"]:
                t_score += 0.8
            tag_scores[tag_id] = t_score

    # Special source-backed boosts
    if item["sourceId"] == "rpgsite":
        tag_scores["RPG"] = tag_scores.get("RPG", 0.0) + 3.0
    if item["lang"] == "zh-TW" and any(k in full_low for k in ("中文", "繁中", "台灣", "台港")):
        tag_scores["繁中化"] = tag_scores.get("繁中化", 0.0) + 2.0

    # Keep top 1–4 relevant tags
    ordered_tags = [
        t for t, sc in sorted(tag_scores.items(), key=lambda kv: (-kv[1], kv[0])) if sc >= 1.5
    ][:4]

    if not ordered_tags:
        fallback_tag = {
            "anime": "新番情報",
            "manga": "連載動態",
            "game": "官方公告",
        }[board]
        ordered_tags = [fallback_tag]

    # Domain relevance & quality rubric (1.0–5.0)
    quality = 3.55
    if len(item["summary"]) >= 90:
        quality += 0.35
    elif len(item["summary"]) >= 50:
        quality += 0.2
    if any(t in ordered_tags for t in ("RPG", "文字冒險", "動畫化", "新番情報", "繁中化", "連載動態")):
        quality += 0.45
    if any(t in ordered_tags for t in ("發售日", "PV預告", "單行本", "特價試玩", "Steam")):
        quality += 0.25
    if item["sourceId"] in (
        "gnn", "rpgsite", "natalie-comic", "animeanime", "pashplus", "lisani",
        "ln-news", "denfami", "game-watch", "gamer-ne-jp", "gamespark", "ann", "gematsu",
    ):
        quality += 0.15
    if top_score < 2.2:
        quality -= 0.65

    quality = round(min(4.9, max(2.6, quality)), 2)

    # Relevance signal: prefer RPG/ADV heavily on game board
    is_rpg_adv = any(t in ordered_tags for t in ("RPG", "文字冒險")) or any(
        kw in full_low
        for kw in (
            "rpg", "visual novel", "adventure", "冒險", "推理", "角色扮演",
            "steam", "switch", "ps5", "indie", "ノベル", "アドベンチャー",
            "falcom", "atlus", "furyu", "level-5", "square enix", "kirby",
        )
    )
    relevant = top_score >= 2.2 and (board != "game" or is_rpg_adv)

    return {
        "board": board,
        "tags": ordered_tags,
        "aiConfidence": round(confidence, 2),
        "aiQualityScore": quality,
        "classifierUsed": "heuristic-multilingual",
        "relevant": relevant,
        "boardSignal": round(top_score, 2),
    }


def build_decision_questions() -> dict[str, Any]:
    questions: dict[str, Any] = {
        "board": {
            "type": "choice",
            "instructions": (
                "Choose the single best primary board for this ACG news item."
            ),
            "criteria": {
                "anime": "TV anime, anime movies, OVAs, voice cast, broadcast dates, or anime trailers.",
                "manga": "Manga serialization, comic volumes, manga artists, light novels, or webtoons.",
                "game": "Video games, especially RPG, JRPG, ARPG, SRPG, visual novels, text adventure (ADV), and Steam/console story games.",
            },
        },
        "is_relevant": {
            "type": "noul",
            "instructions": (
                "Is this genuine ACG news relevant to fans of anime, manga, RPGs, or visual novel / text adventure games "
                "(excluding hardware promos, real-world sports, and unrelated non-ACG news)?"
            ),
            "criteria": {
                "true_description": "Directly covers anime, manga, light novels, RPGs, visual novels, adventure games, or major Japanese/indie games.",
                "false_description": "Hardware ads, unrelated celebrity/crime gossip, real-world sports, or off-topic filler.",
            },
        },
        "quality": {
            "type": "score",
            "instructions": (
                "Rate the informational value, concrete details (dates, titles, trailers, localization, gameplay/staff info), "
                "and appeal to anime/manga/RPG/visual-novel enthusiasts."
            ),
            "criteria": [
                "Very low value: vague fluff, clickbait, or minimal information.",
                "Low value: brief mention with few actionable details.",
                "Solid standard news update with clear title and context.",
                "High value: notable announcement, localization, trailer, release date, or strong RPG/ADV/anime focus.",
                "Headline-grade news: major RPG/visual novel/anime/manga reveal with rich verifiable details.",
            ],
        },
    }
    for q_key, tag_id in TAG_DECISION_KEY_MAP:
        questions[q_key] = {
            "type": "noul",
            "instructions": f"Does the tag '{tag_id}' accurately apply to this ACG news item?",
            "criteria": {
                "true_description": TAG_DESC_MAP[tag_id],
                "false_description": f"The item does not substantially relate to {tag_id}.",
            },
        }
    return questions


def extract_answer_field(ans: Any, field: str, default: Any = None) -> Any:
    if isinstance(ans, dict):
        return ans.get(field, default)
    return getattr(ans, field, default)


def extract_answer_float(ans: Any, field: str, default: float) -> float:
    """Safely parse float fields without clobbering literal 0.0 (critical for Decision 2 [0, 1] noul & 0..4 scores)."""
    if ans is None:
        return default
    val = extract_answer_field(ans, field, None)
    if val is None:
        val = extract_answer_field(ans, "value", None)
    if val is None:
        return default
    try:
        return float(val)
    except (TypeError, ValueError):
        return default


class GeminiPipelineClient:
    """Wrapper over official `google-genai` SDK (with v1beta REST fallback)."""

    def __init__(self, api_key: str | None, ctx: ssl.SSLContext) -> None:
        self.api_key = (api_key or "").strip()
        self.ctx = ctx
        self.sdk_client = None
        self.sdk_decisions_client = None
        self.types_mod = None
        self.decision_disabled = False
        self.writer_disabled = False
        self.decision_calls = 0
        self.writer_calls = 0
        self.decision_model_index = 0
        self.last_decision_model_used: str | None = None

        if not self.api_key:
            return

        try:
            from google import genai
            from google.genai import types as genai_types

            self.types_mod = genai_types
            self.sdk_client = genai.Client(api_key=self.api_key)
            self.sdk_decisions_client = genai.Client(
                api_key=self.api_key,
                http_options={"api_version": "v1beta"},
            )
            print("[INFO] Initialized official google-genai SDK client.")
        except ImportError:
            print("[INFO] google-genai SDK not installed; will use official v1beta REST endpoints with GEMINI_API_KEY.")
        except Exception as exc:
            print(f"[WARN] google-genai SDK init failed ({exc}); falling back to REST/local.")

    @property
    def enabled(self) -> bool:
        return bool(self.api_key)

    def _call_decisions_once(
        self,
        model_name: str,
        text_input: str,
        questions: dict[str, Any],
    ) -> dict[str, Any] | None:
        if self.sdk_decisions_client is not None and hasattr(self.sdk_decisions_client, "decisions"):
            resp = self.sdk_decisions_client.decisions.create(
                model=model_name,
                input=text_input,
                questions=questions,
            )
            return getattr(resp, "answers", None)

        payload = json.dumps(
            {
                "model": model_name,
                "input": text_input,
                "questions": questions,
            },
            ensure_ascii=False,
        ).encode("utf-8")
        req = urllib.request.Request(
            DECISIONS_REST_URL,
            data=payload,
            headers={
                "x-goog-api-key": self.api_key,
                "Content-Type": "application/json",
                "User-Agent": USER_AGENT,
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=15, context=self.ctx) as resp:
            body = json.loads(resp.read().decode("utf-8"))
            return body.get("answers")

    def classify_item_with_decisions(
        self,
        item: dict[str, Any],
        questions: dict[str, Any],
    ) -> dict[str, Any] | None:
        if not self.enabled or self.decision_disabled or self.decision_calls >= MAX_DECISION_CALLS:
            return None

        text_input = (
            f"Source: {item['sourceName']} (lang={item['lang']}, boards={','.join(item['sourceBoards'])})\n"
            f"Categories: {', '.join(item.get('categories', []))}\n"
            f"Title: {item['title']}\n"
            f"Summary: {item['summary']}"
        )

        answers: dict[str, Any] | None = None
        used_model = DECISION_MODEL_CANDIDATES[min(self.decision_model_index, len(DECISION_MODEL_CANDIDATES) - 1)]

        for idx in range(self.decision_model_index, len(DECISION_MODEL_CANDIDATES)):
            model_name = DECISION_MODEL_CANDIDATES[idx]
            try:
                self.decision_calls += 1
                answers = self._call_decisions_once(model_name, text_input, questions)
                used_model = model_name
                self.last_decision_model_used = model_name
                break
            except urllib.error.HTTPError as exc:
                err_body = ""
                try:
                    err_body = exc.read().decode("utf-8", "ignore")[:180].replace("\n", " ")
                except Exception:
                    pass
                print(f"  [WARN] Decisions API ({model_name}) HTTP {exc.code}: {exc.reason} ({err_body})")
                if exc.code == 404 and idx + 1 < len(DECISION_MODEL_CANDIDATES):
                    self.decision_model_index = idx + 1
                    print(f"  [INFO] Switching Decisions model fallback -> {DECISION_MODEL_CANDIDATES[idx + 1]}")
                    continue
                if exc.code in (400, 401, 403, 404, 429):
                    self.decision_disabled = True
                return None
            except Exception as exc:
                err_msg = str(exc)
                print(f"  [WARN] Decisions API ({model_name}) error ({type(exc).__name__}: {err_msg[:120]})")
                if ("404" in err_msg or "NOT_FOUND" in err_msg) and idx + 1 < len(DECISION_MODEL_CANDIDATES):
                    self.decision_model_index = idx + 1
                    print(f"  [INFO] Switching Decisions model fallback -> {DECISION_MODEL_CANDIDATES[idx + 1]}")
                    continue
                if any(code in err_msg for code in ("400", "429", "RESOURCE_EXHAUSTED", "401", "403", "API_KEY")):
                    self.decision_disabled = True
                return None

        if not isinstance(answers, dict) or "board" not in answers:
            return None

        board_ans = answers["board"]
        board = extract_answer_field(board_ans, "choice") or extract_answer_field(board_ans, "value")
        if board not in ("anime", "manga", "game"):
            return None
        board_conf = extract_answer_float(board_ans, "confidence", 0.85)

        rel_ans = answers.get("is_relevant")
        rel_prob = extract_answer_float(rel_ans, "noul", 0.9)

        qual_ans = answers.get("quality")
        raw_rubric = extract_answer_float(qual_ans, "score", 2.8)
        # Rubric has 5 levels (indices 0..4) -> map linearly to 1.0..5.0
        quality_score = round(min(5.0, max(1.0, 1.0 + raw_rubric)), 2)

        tag_probs: list[tuple[float, str]] = []
        for q_key, tag_id in TAG_DECISION_KEY_MAP:
            t_ans = answers.get(q_key)
            if t_ans is None:
                continue
            prob = extract_answer_float(t_ans, "noul", 0.0)
            if prob >= 0.50:
                tag_probs.append((prob, tag_id))
        tag_probs.sort(key=lambda x: (-x[0], x[1]))
        chosen_tags = [t for _, t in tag_probs[:4]]
        if not chosen_tags:
            chosen_tags = [
                {"anime": "新番情報", "manga": "連載動態", "game": "官方公告"}[board]
            ]

        return {
            "board": board,
            "tags": chosen_tags,
            "aiConfidence": round(min(1.0, max(0.0, board_conf)), 2),
            "aiQualityScore": quality_score,
            "classifierUsed": used_model,
            "relevant": rel_prob >= 0.5,
            "boardSignal": round(board_conf * 5.0, 2),
        }

    def generate_article_with_flash(
        self,
        board: str,
        style: str,
        style_label: str,
        cluster: list[dict[str, Any]],
        boost_tags: list[str],
    ) -> dict[str, Any] | None:
        if not self.enabled or self.writer_disabled or not cluster:
            return None

        board_info = BOARD_META[board]
        news_briefs = []
        for idx, n in enumerate(cluster, 1):
            news_briefs.append(
                f"{idx}. [{n['sourceName']} / {n['lang']} / {n['publishedAt'][:10]}] "
                f"標題：{n['title']}\n   摘要：{n['summary']}\n   標籤：{', '.join(n['tags'])}"
            )
        news_block = "\n".join(news_briefs)
        style_instruction = {
            "deep": "請以深度專題分析筆法，解析作品世界觀、玩法/製作系統亮點、跨媒體策略與對玩家/觀眾的意義。",
            "digest": "請以重點懶人包筆法，幫讀者快速掌握這幾則跨語系情報的核心看點、共通趨勢與必追項目。",
            "release": "請以發售與特價情報筆法，清楚整理發售時程、登陸平台、繁中化/單行本/試玩動態與入手建議。",
        }[style]

        prompt = (
            f"你是 CYBER ACG RADAR 的資深動漫與 RPG／文字冒險遊戲編輯，請使用自然流暢的「台灣繁體中文」"
            f"將以下 {board_info['zh']}（{board_info['en']}）板塊的真實即時新聞整合成一篇原創專題文章。\n\n"
            f"文章風格：{style_label}（{style}）\n"
            f"風格要求：{style_instruction}\n"
            f"社群高分關注傾向（可優先強化相關視角）：{', '.join(boost_tags) if boost_tags else 'RPG, 文字冒險, 新番情報'}\n\n"
            f"嚴格規定：\n"
            f"1. 僅根據以下新聞事實撰寫，不可捏造未出現的日期、售價或角色。\n"
            f"2. 產出 JSON 物件，欄位包含：title（22-42字吸睛繁中標題）、summary（70-130字精煉導讀）、"
            f"sections（3至4個段落，每段含 heading 與 90-180字 body）。\n"
            f"3. 聚焦動漫、漫畫與 RPG／文字冒險遊戲，避免偏離主題。\n\n"
            f"來源新聞：\n{news_block}"
        )

        json_schema = {
            "type": "object",
            "properties": {
                "title": {"type": "string"},
                "summary": {"type": "string"},
                "sections": {
                    "type": "array",
                    "items": {
                        "type": "object",
                        "properties": {
                            "heading": {"type": "string"},
                            "body": {"type": "string"},
                        },
                        "required": ["heading", "body"],
                    },
                },
            },
            "required": ["title", "summary", "sections"],
        }

        for model_name in WRITER_MODEL_CANDIDATES:
            try:
                self.writer_calls += 1
                raw_text = ""
                if self.sdk_client is not None and self.types_mod is not None:
                    resp = self.sdk_client.models.generate_content(
                        model=model_name,
                        contents=prompt,
                        config=self.types_mod.GenerateContentConfig(
                            response_mime_type="application/json",
                            response_schema=json_schema,
                            temperature=0.4,
                        ),
                    )
                    raw_text = (getattr(resp, "text", "") or "").strip()
                else:
                    url = FLASH_REST_URL_TMPL.format(model=model_name)
                    payload = json.dumps(
                        {
                            "contents": [{"parts": [{"text": prompt}]}],
                            "generationConfig": {
                                "responseMimeType": "application/json",
                                "responseSchema": json_schema,
                                "temperature": 0.4,
                            },
                        },
                        ensure_ascii=False,
                    ).encode("utf-8")
                    req = urllib.request.Request(
                        url,
                        data=payload,
                        headers={
                            "x-goog-api-key": self.api_key,
                            "Content-Type": "application/json",
                            "User-Agent": USER_AGENT,
                        },
                        method="POST",
                    )
                    with urllib.request.urlopen(req, timeout=65, context=self.ctx) as resp:
                        data = json.loads(resp.read().decode("utf-8"))
                        candidates = data.get("candidates") or []
                        if candidates:
                            parts = candidates[0].get("content", {}).get("parts", [])
                            raw_text = "".join(p.get("text", "") for p in parts).strip()

                if not raw_text:
                    continue
                parsed = json.loads(raw_text)
                if (
                    isinstance(parsed, dict)
                    and parsed.get("title")
                    and parsed.get("summary")
                    and isinstance(parsed.get("sections"), list)
                    and len(parsed["sections"]) >= 2
                ):
                    check_blob = parsed["title"] + parsed["summary"] + "".join(
                        s.get("heading", "") + s.get("body", "") for s in parsed["sections"]
                    )
                    if is_excluded(check_blob):
                        return None
                    # Polite pacing between sequential calls to respect free-tier RPM
                    time.sleep(1.5)
                    return {
                        "title": parsed["title"].strip(),
                        "summary": parsed["summary"].strip(),
                        "sections": [
                            {
                                "heading": str(s.get("heading", "")).strip(),
                                "body": str(s.get("body", "")).strip(),
                            }
                            for s in parsed["sections"][:4]
                            if s.get("heading") and s.get("body")
                        ],
                        "writerUsed": model_name,
                    }
            except urllib.error.HTTPError as exc:
                print(f"  [WARN] Flash writer ({model_name}) HTTP {exc.code}: {exc.reason}")
                if exc.code in (401, 403):
                    self.writer_disabled = True
                    return None
                if exc.code == 429:
                    time.sleep(4.0)
                    continue
            except Exception as exc:
                err_msg = str(exc)
                print(f"  [WARN] Flash writer ({model_name}) error: {err_msg[:140]}")
                if any(code in err_msg for code in ("401", "403", "API_KEY_INVALID")):
                    self.writer_disabled = True
                    return None
                if any(code in err_msg for code in ("429", "RESOURCE_EXHAUSTED")):
                    time.sleep(4.0)
                    continue
        return None


def select_balanced_board_items(
    classified_items: list[dict[str, Any]],
    board: str,
    target: int = TARGET_PER_BOARD,
) -> list[dict[str, Any]]:
    """Select rich, deduplicated, multilingual items for a single board."""
    pool = [it for it in classified_items if it["board"] == board]
    # Prefer AI-verified relevant items first, then higher quality + recency
    pool.sort(
        key=lambda x: (
            1 if x.get("relevant", True) else 0,
            1 if str(x.get("classifierUsed", "")).startswith("gemini-decision-") else 0,
            x["aiQualityScore"],
            x["publishedDt"].timestamp(),
        ),
        reverse=True,
    )

    selected: list[dict[str, Any]] = []
    selected_urls: set[str] = set()
    lang_counts: Counter[str] = Counter()
    source_counts: Counter[str] = Counter()

    # Pass 1: guarantee multilingual balance (zh-TW, ja, en) & source diversity
    desired_lang_floors = {"zh-TW": 5, "ja": 8, "en": 5}
    for lang, floor_n in desired_lang_floors.items():
        per_src_cap = 3 if lang == "ja" else 4
        for it in pool:
            if lang_counts[lang] >= floor_n or len(selected) >= target:
                break
            if it["lang"] != lang or it["normUrl"] in selected_urls:
                continue
            if source_counts[it["sourceId"]] >= per_src_cap:
                continue
            selected.append(it)
            selected_urls.add(it["normUrl"])
            lang_counts[lang] += 1
            source_counts[it["sourceId"]] += 1

    # Pass 2: fill remaining slots with top-scoring items while avoiding single-source flood
    for max_per_source in (5, 8, 18):
        for it in pool:
            if len(selected) >= target:
                break
            if it["normUrl"] in selected_urls:
                continue
            if source_counts[it["sourceId"]] >= max_per_source:
                continue
            selected.append(it)
            selected_urls.add(it["normUrl"])
            lang_counts[it["lang"]] += 1
            source_counts[it["sourceId"]] += 1

    # Sort final board list by newest publishedAt first
    selected.sort(key=lambda x: x["publishedDt"], reverse=True)
    return selected


def assign_stable_news_id(board: str, link: str) -> str:
    digest = hashlib.sha1(link.encode("utf-8")).hexdigest()[:10]
    return f"news-{board}-{digest}"


def extract_work_highlight(title: str) -> str:
    """Pull a crisp quoted title or short phrase from a live headline for Chinese synthesis."""
    for pattern in (r"《([^》]{2,26})》", r"『([^』]{2,26})』", r"「([^」]{2,26})」", r"'([^']{3,32})'"):
        m = re.search(pattern, title)
        if m:
            return m.group(1).strip()
    clean = re.sub(r"\s+", " ", title).strip()
    if len(clean) <= 28:
        return clean
    return clean[:26].rstrip(" ,;:-—–") + "…"


def lang_label_zh(lang: str) -> str:
    return {"zh-TW": "繁中媒體", "ja": "日本一手源", "en": "英文外媒"}.get(lang, lang)


def pick_cluster_for_style(
    board_news: list[dict[str, Any]],
    style: str,
    boost_tags: list[str],
    used_primary_ids: set[str],
) -> list[dict[str, Any]]:
    """Cluster 4-5 real News items tailored to each editorial style."""
    style_tag_prefs = {
        "deep": {"RPG", "文字冒險", "動畫化", "連載動態", "新番情報"},
        "digest": {"官方公告", "PV預告", "新番情報", "RPG", "連載動態"},
        "release": {"發售日", "特價試玩", "單行本", "繁中化", "Steam"},
    }[style]

    def score_item(n: dict[str, Any]) -> tuple[float, float]:
        tags = set(n["tags"])
        s = float(n["aiQualityScore"])
        s += 1.4 * len(tags & style_tag_prefs)
        s += 0.65 * len(tags & set(boost_tags))
        if n["lang"] == "zh-TW":
            s += 0.55
        if n["id"] not in used_primary_ids:
            s += 1.15
        return (s, n["aiConfidence"])

    ranked = sorted(board_news, key=score_item, reverse=True)
    cluster: list[dict[str, Any]] = []
    seen_langs: set[str] = set()
    seen_sources: set[str] = set()

    # Prefer cross-source & multilingual diversity inside each synthesized article
    for item in ranked:
        if len(cluster) >= 5:
            break
        if len(cluster) < 3 and item["sourceId"] in seen_sources and len(ranked) >= 6:
            continue
        cluster.append(item)
        seen_langs.add(item["lang"])
        seen_sources.add(item["sourceId"])

    # If we still missed zh-TW or ja/en diversity and pool has it, swap last slot cleanly
    if len(cluster) < 4:
        for item in ranked:
            if item not in cluster:
                cluster.append(item)
            if len(cluster) >= min(4, len(board_news)):
                break

    if cluster:
        used_primary_ids.add(cluster[0]["id"])
        if len(cluster) > 1:
            used_primary_ids.add(cluster[1]["id"])
    return cluster


def build_structured_fallback_article(
    board: str,
    style: str,
    style_label: str,
    cluster: list[dict[str, Any]],
    boost_tags: list[str],
    now_dt: dt.datetime,
) -> dict[str, Any]:
    """Generate a high-readability, grounded Traditional Chinese article from real live News."""
    date_tag = now_dt.strftime("%m/%d")
    lead = cluster[0]
    second = cluster[1] if len(cluster) > 1 else cluster[0]
    lead_work = extract_work_highlight(lead["title"])
    second_work = extract_work_highlight(second["title"])

    sources_zh = "、".join(dict.fromkeys(n["sourceName"] for n in cluster))
    langs_zh = "／".join(dict.fromkeys(lang_label_zh(n["lang"]) for n in cluster))
    top_tags = [
        t
        for t, _ in Counter(tag for n in cluster for tag in n["tags"]).most_common(4)
    ]
    tags_hash = " ".join(f"#{t}" for t in top_tags)
    boost_hits = [t for t in boost_tags if t in top_tags]

    # Craft board- & style-specific crisp Traditional Chinese title & summary
    if board == "anime":
        title_map = {
            "deep": f"【動畫深度剖析】從《{lead_work}》看近期新番與劇場版企劃佈局",
            "digest": f"【{date_tag} 動畫重點懶人包】《{lead_work}》等 {len(cluster)} 則跨語系新番速報",
            "release": f"【動畫檔期與聯動情報】《{lead_work}》最新放送、活動與 PV 時程總整",
        }
        angle_desc = "聚焦新番放送節奏、劇場版企劃、聲優陣容與跨媒體宣傳策略"
    elif board == "manga":
        title_map = {
            "deep": f"【漫畫深度觀察】《{lead_work}》領銜！連載新作與跨媒體動畫化趨勢",
            "digest": f"【{date_tag} 漫畫重點懶人包】《{lead_work}》與近期 {len(cluster)} 大話題連載彙整",
            "release": f"【單行本與新連載情報】《{lead_work}》等近期新刊發售、大賞與改編動態",
        }
        angle_desc = "統整日本與歐美繁中漫畫媒體的連載動態、單行本新刊與動畫化改編訊號"
    else:
        title_map = {
            "deep": f"【RPG／文字冒險系統分析】《{lead_work}》與近期敘事玩法設計亮點解析",
            "digest": f"【{date_tag} RPG／ADV 重點懶人包】《{lead_work}》等 {len(cluster)} 則新作情報一覽",
            "release": f"【發售日與 Steam 情報】《{lead_work}》領軍！近期 RPG／冒險遊戲發售與試玩追蹤",
        }
        angle_desc = "專注整理 RPG 系統設計、文字冒險／視覺小說敘事新作，以及 Steam 與家機最新發售情報"

    title = title_map[style]
    summary = (
        f"本篇{style_label}橫跨 {sources_zh} 共 {len(cluster)} 則即時報導（涵蓋{langs_zh}），"
        f"{angle_desc}。核心焦點包含《{lead_work}》與《{second_work}》，"
        f"並對應關鍵標籤 {tags_hash}，協助讀者一次掌握多源一手重點。"
    )

    # Build 3–4 grounded, readable sections referencing real titles & summaries
    overview_lines = []
    for idx, n in enumerate(cluster[:3], 1):
        snippet = truncate_summary(n["summary"], 115)
        overview_lines.append(
            f"（{idx}）[{n['sourceName']}] {n['title']}——{snippet}"
        )

    section_1 = {
        "heading": (
            "一、本波焦點核心總覽"
            if style != "release"
            else "一、近期重點發售與時程清單"
        ),
        "body": " ".join(overview_lines),
    }

    # Section 2: Cross-language synthesis & deeper breakdown
    zh_items = [n for n in cluster if n["lang"] == "zh-TW"]
    ja_items = [n for n in cluster if n["lang"] == "ja"]
    en_items = [n for n in cluster if n["lang"] == "en"]
    cross_parts = []
    if zh_items:
        cross_parts.append(
            f"繁體中文圈方面，{zh_items[0]['sourceName']}率先聚焦《{extract_work_highlight(zh_items[0]['title'])}》，"
            f"提供台灣玩家與觀眾最直接的中文資訊脈絡。"
        )
    if ja_items:
        cross_parts.append(
            f"日本一手來源（{ja_items[0]['sourceName']}）則進一步揭露《{extract_work_highlight(ja_items[0]['title'])}》的官方企劃與原汁原味細節。"
        )
    if en_items:
        cross_parts.append(
            f"歐美外媒（{en_items[0]['sourceName']}）同步追蹤《{extract_work_highlight(en_items[0]['title'])}》，反映全球市場與海外發行的熱度走向。"
        )

    if style == "deep":
        sec2_heading = "二、跨語系情報脈絡與系統／製作觀察"
        sec2_extra = (
            "綜合多方報導可見，近期作品普遍強化世界觀敘事深度與跨平台同步曝光策略；"
            "無論是主線劇情的懸疑張力，或是角色養成與改編還原度，都成為核心受眾評估是否入坑的關鍵指標。"
        )
    elif style == "release":
        sec2_heading = "二、平台佈局、繁中化與入手節奏解析"
        sec2_extra = (
            "對關注發售日與試玩版的玩家與讀者而言，建議先將重點作品加入追蹤清單，"
            "留意官方 PV、Steam 商店頁繁中語言標記以及實體通路特典資訊，避免錯過首發窗口。"
        )
    else:
        sec2_heading = "二、三語一手媒體動態速讀"
        sec2_extra = (
            "透過將繁中、日文與英文三大來源去重整合，能有效減少重複轉載的閱讀成本，"
            "第一時間比對各家媒體補充的獨家細節。"
        )

    section_2 = {
        "heading": sec2_heading,
        "body": " ".join(cross_parts) + " " + sec2_extra,
    }

    # Section 3: Remaining items & radar takeaway
    extra_items = cluster[3:]
    extra_note = ""
    if extra_items:
        extra_titles = "；".join(
            f"[{n['sourceName']}] {n['title']}" for n in extra_items
        )
        extra_note = f"同場值得順手關注的延伸快訊還包含：{extra_titles}。"

    boost_note = (
        f"此外，本次整理特別呼應社群高分關注標籤（{'、'.join(boost_hits)}），強化對應題材的選題權重。"
        if boost_hits
        else f"本次選題依據雷達品質評分與標籤分布（{'、'.join(top_tags)}）自動聚合排序。"
    )

    section_3 = {
        "heading": "三、雷達觀察重點與延伸追蹤建議",
        "body": (
            f"{extra_note} {boost_note} "
            f"讀者可點擊下方「原始參考來源」直達各大媒體完整原文，或在卡片給予 1～5 顆星評分，"
            f"即時微調個人推流權重與下一輪 AI 專題選題方向。"
        ).strip(),
    }

    return {
        "title": title,
        "summary": summary,
        "sections": [section_1, section_2, section_3],
        "writerUsed": "structured-fallback",
    }


def synthesize_articles_for_board(
    board: str,
    board_news: list[dict[str, Any]],
    boost_tags: list[str],
    gemini: GeminiPipelineClient,
    now_dt: dt.datetime,
    existing_real_articles: dict[tuple[str, str], dict[str, Any]] | None = None,
    deleted_keys: set[str] | None = None,
    hide_fallback: bool = False,
) -> list[dict[str, Any]]:
    articles: list[dict[str, Any]] = []
    used_primary_ids: set[str] = set()
    existing_real = existing_real_articles or {}
    deleted = deleted_keys or set()

    for idx, (style, style_label) in enumerate(ARTICLE_STYLES, 1):
        art_id = f"article-{board}-{style}-1"
        if sanitize_firebase_key(art_id) in deleted:
            continue

        cluster = pick_cluster_for_style(board_news, style, boost_tags, used_primary_ids)
        if not cluster:
            continue

        generated = gemini.generate_article_with_flash(
            board=board,
            style=style,
            style_label=style_label,
            cluster=cluster,
            boost_tags=boost_tags,
        )
        if generated is None:
            preserved = existing_real.get((board, style))
            if preserved is not None:
                articles.append(preserved)
                continue
            if hide_fallback:
                continue
            generated = build_structured_fallback_article(
                board=board,
                style=style,
                style_label=style_label,
                cluster=cluster,
                boost_tags=boost_tags,
                now_dt=now_dt,
            )

        tag_counter = Counter(t for n in cluster for t in n["tags"])
        article_tags = [t for t, _ in tag_counter.most_common(4)]
        if not article_tags:
            article_tags = [cluster[0]["tags"][0]]

        source_ids = list(dict.fromkeys(n["sourceId"] for n in cluster))
        related_news_ids = [n["id"] for n in cluster]
        related_links = [
            {
                "title": n["title"],
                "url": n["link"],
                "sourceName": n["sourceName"],
            }
            for n in cluster
        ]

        avg_cluster_score = sum(n["aiQualityScore"] for n in cluster) / len(cluster)
        article_quality = round(min(4.95, max(3.8, avg_cluster_score + 0.28)), 2)

        # Offset timestamps slightly by style so ordering is deterministic & recent
        pub_dt = now_dt - dt.timedelta(minutes=(idx - 1) * 12)
        articles.append(
            {
                "id": f"article-{board}-{style}-1",
                "board": board,
                "title": generated["title"],
                "style": style,
                "styleLabel": style_label,
                "summary": generated["summary"],
                "sections": generated["sections"],
                "tags": article_tags,
                "sourceIds": source_ids,
                "relatedNewsIds": related_news_ids,
                "relatedLinks": related_links,
                "lang": "zh-TW",
                "publishedAt": format_published_iso(pub_dt),
                "aiQualityScore": article_quality,
                "writerUsed": generated["writerUsed"],
            }
        )

    return articles


def convert_cached_news_to_prescored(
    cached_items: list[dict[str, Any]],
    source: dict[str, Any],
) -> list[dict[str, Any]]:
    """Reuse previously classified news items for sources whose per-source interval is not due yet."""
    reused: list[dict[str, Any]] = []
    for item in cached_items:
        link = str(item.get("link") or "").strip()
        title = str(item.get("title") or "").strip()
        if not link or not title:
            continue
        pub_dt = parse_timestamp(item.get("publishedAt"))
        reused.append(
            {
                "title": title,
                "summary": str(item.get("summary") or title),
                "link": link,
                "normUrl": normalize_url(link),
                "sourceId": source["id"],
                "sourceName": source["name"],
                "lang": source["lang"],
                "sourceBoards": source["boards"],
                "categories": [],
                "publishedDt": pub_dt,
                "publishedAt": format_published_iso(pub_dt),
                "board": item.get("board") if item.get("board") in ("anime", "manga", "game") else source["boards"][0],
                "tags": list(item.get("tags") or ["官方公告"]),
                "aiConfidence": float(item.get("aiConfidence") or 0.85),
                "aiQualityScore": float(item.get("aiQualityScore") or 3.8),
                "classifierUsed": str(item.get("classifierUsed") or "cached-interval"),
                "relevant": True,
                "boardSignal": 4.0,
                "reusedFromCache": True,
            }
        )
    return reused


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="CYBER ACG RADAR multilingual RSS & Gemini AI pipeline")
    parser.add_argument(
        "--force",
        action="store_true",
        help="Ignore Firebase pushIntervalHours schedule gate and force a full live update.",
    )
    args = parser.parse_args(argv)

    start_ts = time.time()
    now_dt = now_taipei()
    ctx = make_ssl_context()

    event_name = os.environ.get("GITHUB_EVENT_NAME", "").strip().lower()
    env_force = os.environ.get("FORCE_RUN", "").strip().lower() in ("1", "true", "yes")
    is_scheduled_run = event_name == "schedule" and not args.force and not env_force

    print("=== CYBER ACG RADAR // Pipeline Run ===")
    print(f"Timestamp (Taipei): {format_updated_at(now_dt)} | Event: {event_name or 'local'} | Force: {args.force or env_force}")

    # 1. Read Firebase community boost tags, admin config & previous local snapshot
    community_boost_tags, firebase_live = fetch_firebase_boost_tags(ctx)
    admin_state = fetch_firebase_admin_state(ctx)
    deleted_keys: set[str] = admin_state["deleted_keys"]
    hide_fallback: bool = admin_state["hide_fallback"]
    deleted_source_ids: set[str] = admin_state["deleted_source_ids"]
    admin_custom_sources: list[dict[str, Any]] = admin_state["custom_sources"]
    push_interval_hours: int = admin_state["push_interval_hours"]
    source_intervals: dict[str, int] = admin_state["source_intervals"]

    snapshot = load_existing_radar_snapshot(OUTPUT_PATH)
    existing_real_articles: dict[tuple[str, str], dict[str, Any]] = snapshot["real_articles"]
    existing_news_by_source: dict[str, list[dict[str, Any]]] = snapshot["news_by_source"]
    prev_source_last_fetched: dict[str, str] = snapshot["source_last_fetched_at"]

    # Dynamic schedule gate: allows hourly GitHub Actions cron to obey admin pushIntervalHours
    if is_scheduled_run:
        if push_interval_hours == 0:
            print("[SKIP] Admin paused scheduled RSS pushes (pushIntervalHours=0). Exiting cleanly.")
            return 0
        prev_updated_dt = snapshot["updated_dt"]
        if prev_updated_dt is not None:
            elapsed_sec = (now_dt - prev_updated_dt).total_seconds()
            required_sec = push_interval_hours * 3600 - CRON_JITTER_GRACE_SECONDS
            if 0 <= elapsed_sec < required_sec:
                print(
                    f"[SKIP] Last update was {elapsed_sec / 3600:.2f}h ago "
                    f"(< {push_interval_hours}h configured push interval). Skipping this hourly tick."
                )
                return 0
    print(f"[INFO] Active push schedule: every {push_interval_hours}h (0=paused) | per-source overrides: {len(source_intervals)}")

    # 2. Build active source list (built-in minus admin-deleted + admin custom RSS)
    fetch_candidates: list[dict[str, Any]] = []
    for src in SOURCES:
        if src["id"] in deleted_source_ids:
            print(f"  [SKIP] Built-in source '{src['id']}' ({src['name']}) deleted by admin config.")
            continue
        fetch_candidates.append(src)
    for csrc in admin_custom_sources:
        if csrc["id"] not in deleted_source_ids:
            fetch_candidates.append(csrc)

    # 3. Fetch live RSS/RDF/Atom feeds across zh-TW, ja, en (with per-source interval reuse)
    print(f"\n[Stage 0] Fetching live multilingual ACG RSS feeds ({len(fetch_candidates)} active sources)...")
    raw_items: list[dict[str, Any]] = []
    reused_prescored: list[dict[str, Any]] = []
    active_source_ids: set[str] = set()
    new_source_last_fetched: dict[str, str] = dict(prev_source_last_fetched)
    sources_to_fetch_now: list[dict[str, Any]] = []

    for src in fetch_candidates:
        sid = src["id"]
        per_src_hrs = source_intervals.get(sid, 0)
        if is_scheduled_run and per_src_hrs > 0 and sid in prev_source_last_fetched and existing_news_by_source.get(sid):
            last_dt = parse_updated_at(prev_source_last_fetched[sid])
            if last_dt is not None:
                src_elapsed = (now_dt - last_dt).total_seconds()
                if 0 <= src_elapsed < (per_src_hrs * 3600 - CRON_JITTER_GRACE_SECONDS):
                    cached_list = convert_cached_news_to_prescored(existing_news_by_source[sid], src)
                    if cached_list:
                        print(f"  [HOLD] {sid:14s} ({src['lang']:5s}) -> {len(cached_list):2d} cached items (next refresh every {per_src_hrs}h)")
                        reused_prescored.extend(cached_list)
                        active_source_ids.add(sid)
                        continue
        sources_to_fetch_now.append(src)

    with ThreadPoolExecutor(max_workers=6) as pool:
        fut_to_src = {pool.submit(fetch_rss_source, src, ctx): src for src in sources_to_fetch_now}
        for fut in as_completed(fut_to_src):
            src = fut_to_src[fut]
            try:
                fetched = fut.result()
            except Exception as exc:
                print(f"  [WARN] {src['id']:14s} fetch raised {exc}")
                fetched = []
            if fetched:
                active_source_ids.add(src["id"])
                raw_items.extend(fetched)
                new_source_last_fetched[src["id"]] = format_published_iso(now_dt)

    print(
        f"Total raw fetched items: {len(raw_items)} (+{len(reused_prescored)} cached-interval) "
        f"from {len(active_source_ids)}/{len(fetch_candidates)} active sources"
    )
    if not raw_items and not reused_prescored:
        print("[ERROR] Zero RSS items fetched from all sources. Aborting without overwriting valid data.")
        return 1

    deduped = deduplicate_raw_items(raw_items)
    print(f"After deduplication: {len(deduped)} unique fresh items")

    # 4. Stage 1 Classification: Gemini Decision 2 (when GEMINI_API_KEY set) + heuristic fallback
    print("\n[Stage 1] Classifying board, multi-label Tags & rubric quality score...")
    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    gemini = GeminiPipelineClient(api_key=api_key, ctx=ctx)
    decision_questions = build_decision_questions()

    # Pre-score fresh items with heuristic to prioritize the best candidates for Decisions API quota
    pre_scored: list[dict[str, Any]] = []
    for item in deduped:
        heur = heuristic_classify(item)
        merged = {**item, **heur}
        pre_scored.append(merged)

    # Select balanced top 25 per board as candidates for Decisions API refinement
    decision_candidates: list[dict[str, Any]] = []
    seen_cand_urls: set[str] = set()
    for b in ("anime", "manga", "game"):
        for cand in select_balanced_board_items(pre_scored, b, target=25):
            if cand["normUrl"] not in seen_cand_urls:
                seen_cand_urls.add(cand["normUrl"])
                decision_candidates.append(cand)

    decision_success_count = 0
    if gemini.enabled and decision_candidates:
        print(f"  GEMINI_API_KEY detected -> invoking {DECISION_MODEL} (Decisions API v1beta) on {len(decision_candidates)} candidates...")
        with ThreadPoolExecutor(max_workers=4) as pool:
            fut_map = {
                pool.submit(gemini.classify_item_with_decisions, item, decision_questions): item
                for item in decision_candidates
            }
            for fut in as_completed(fut_map):
                item = fut_map[fut]
                dec = fut.result()
                if dec is not None:
                    item.update(dec)
                    decision_success_count += 1
        print(
            f"  Decisions API ({gemini.last_decision_model_used or DECISION_MODEL}) "
            f"classified {decision_success_count}/{len(decision_candidates)} items."
        )
    else:
        print("  GEMINI_API_KEY not set -> using multilingual heuristic classifier fallback.")

    # Merge any cached-interval items without duplicating fresh URLs
    fresh_urls = {it["normUrl"] for it in pre_scored}
    for cached_it in reused_prescored:
        if cached_it["normUrl"] not in fresh_urls:
            pre_scored.append(cached_it)

    # 5. Select balanced, rich News items per board
    final_news: list[dict[str, Any]] = []
    board_news_map: dict[str, list[dict[str, Any]]] = {}

    for board in ("anime", "manga", "game"):
        chosen = select_balanced_board_items(pre_scored, board, target=TARGET_PER_BOARD)
        formatted_list: list[dict[str, Any]] = []
        for it in chosen:
            nid = assign_stable_news_id(board, it["link"])
            if sanitize_firebase_key(nid) in deleted_keys:
                continue
            news_obj = {
                "id": nid,
                "board": board,
                "title": it["title"],
                "summary": it["summary"],
                "link": it["link"],
                "sourceId": it["sourceId"],
                "sourceName": it["sourceName"],
                "lang": it["lang"],
                "publishedAt": it["publishedAt"],
                "tags": it["tags"],
                "aiConfidence": it["aiConfidence"],
                "aiQualityScore": it["aiQualityScore"],
                "classifierUsed": it["classifierUsed"],
            }
            formatted_list.append(news_obj)
            final_news.append(news_obj)
        board_news_map[board] = formatted_list
        lang_dist = dict(Counter(n["lang"] for n in formatted_list))
        print(f"  Board '{board:5s}': {len(formatted_list):2d} news items | langs={lang_dist}")

    # 6. Stage 2 Article Synthesis: Sequential Gemini Flash cascade (respects free-tier RPM) + fallback
    print("\n[Stage 2] Synthesizing original Traditional Chinese Articles (3 styles x 3 boards)...")
    final_articles: list[dict[str, Any]] = []
    board_articles: dict[str, list[dict[str, Any]]] = {}
    for board in ("anime", "manga", "game"):
        board_articles[board] = synthesize_articles_for_board(
            board,
            board_news_map[board],
            community_boost_tags,
            gemini,
            now_dt,
            existing_real_articles=existing_real_articles,
            deleted_keys=deleted_keys,
            hide_fallback=hide_fallback,
        )

    for board in ("anime", "manga", "game"):
        arts = board_articles.get(board, [])
        final_articles.extend(arts)
        print(f"  Board '{board:5s}': {len(arts)} synthesized articles ({', '.join(a['writerUsed'] for a in arts)})")

    real_writers = [
        a["writerUsed"]
        for a in final_articles
        if a.get("writerUsed") and "fallback" not in a["writerUsed"].lower()
    ]
    flash_used = len(real_writers) > 0
    actual_decision_model = gemini.last_decision_model_used or DECISION_MODEL
    classifier_engine = (
        actual_decision_model
        if decision_success_count > 0
        else f"heuristic-multilingual (ready for {DECISION_MODEL})"
    )
    writer_engine = (
        real_writers[0]
        if flash_used
        else f"structured-fallback (ready for {WRITER_MODEL})"
    )

    output_payload: dict[str, Any] = {
        "updatedAt": format_updated_at(now_dt),
        "aiEngine": {
            "classifier": classifier_engine,
            "writer": writer_engine,
            "communityBoostTags": community_boost_tags,
        },
        "scheduleConfig": {
            "pushIntervalHours": push_interval_hours,
            "cronBaseHours": 1,
            "sourceIntervals": source_intervals,
        },
        "sourceLastFetchedAt": new_source_last_fetched,
        "adminDeletedSourceIds": sorted(deleted_source_ids),
        "sources": SOURCES,
        "defaultTags": DEFAULT_TAGS,
        "news": final_news,
        "articles": final_articles,
    }

    OUTPUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    with OUTPUT_PATH.open("w", encoding="utf-8") as fh:
        json.dump(output_payload, fh, ensure_ascii=False, indent=2)
        fh.write("\n")

    elapsed = time.time() - start_ts
    print(f"\n[DONE] Wrote {OUTPUT_PATH} ({OUTPUT_PATH.stat().st_size:,} bytes) in {elapsed:.1f}s")
    print(
        f"Summary: {len(final_news)} news, {len(final_articles)} articles, "
        f"{len(SOURCES)} built-in sources (+{len(admin_custom_sources)} custom, -{len(deleted_source_ids)} deleted), "
        f"classifier={classifier_engine}, writer={writer_engine}, firebaseLive={firebase_live}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
