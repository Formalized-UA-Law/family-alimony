#!/usr/bin/env python3
"""Extract Family Code shares of earnings that are already written.

Article 183, part 5, states the court-order schedule: one quarter for one
child, one third for two, and one half for three or more. The same sentence
caps that order at ten subsistence minimums per child. A subsistence minimum
is not a share of earnings, so the cap stays in JSON.

Article 187, part 3, writes one half of wages as the withholding threshold
that a deduction may still cross. That half is not the court-order schedule.

Lines after ``### Розділ VII ПРИКІНЦЕВІ ПОЛОЖЕННЯ`` are not read as articles.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CORPUS = ROOT.parent / "source-of-truth"
DEFAULT_SKELETON = ROOT.parent / "skeleton"

CORPUS_COMMIT = "736055ecb1cecf8a1a739a04ae59545ebcbd44fd"
SKELETON_COMMIT = "19efb0127dc0829e390e164e9a661e62ed630a57"
SOURCE_SHA256 = "bc3d26866b252f85fd0aebf5eb7b9db76cf62f5363180fa379bc8ad4a9c4892f"
NREG = "2947-14"
EDITION_DATE = "2026-08-05"
EXPECTED_ARTICLES = 286
FINAL_LINE = 4914

HEADING_RE = re.compile(r"^###### Стаття\s+(\d+(?:\s*-\s*\d+)*)\.?\s*(.*)$")
SECTION_RE = re.compile(r"^#{1,5}\s+\S")
PART_RE = re.compile(r"^(\d+)\\\.(?:\s|$)")
LINK_RE = re.compile(r"\[([^\]]*)\]\([^)]*\)")

SHARE_WORDS = {
    "чверть": (1, 4),
    "чверті": (1, 4),
    "чвертю": (1, 4),
    "третина": (1, 3),
    "третини": (1, 3),
    "третину": (1, 3),
    "половина": (1, 2),
    "половини": (1, 2),
    "половину": (1, 2),
    "половиною": (1, 2),
}
SHARE_STEMS = ("чверт", "третин", "половин")
CAP_WORDS = {"десяти": 10, "десять": 10}
WAGE_STEM = "заробіт"
# A sum written as a percentage of the subsistence minimum, and what it is.
PERCENT_PHRASE = "50 відсотків прожиткового мінімуму"
PERCENT_ROLES = {
    "мінімальний гарантований розмір аліментів": "floor",
    "судового наказу про стягнення аліментів": "fixedOrder",
    "тимчасова державна допомога": "stateAid",
    "сукупний розмір аліментів": "relativesFloor",
}


class ParseError(ValueError):
    pass


def parse_key(raw: str) -> tuple[int, ...]:
    parts = tuple(int(piece) for piece in re.split(r"\s*-\s*", raw) if piece)
    if not parts or len(parts) > 3 or any(part <= 0 for part in parts):
        raise ParseError(f"article key: {raw}")
    return parts


def code_of(key: tuple[int, ...]) -> int:
    a = key[0]
    b = key[1] if len(key) > 1 else 0
    c = key[2] if len(key) > 2 else 0
    if b >= 100 or c >= 100:
        raise ParseError(f"article key does not fit the code: {key}")
    return a * 10000 + b * 100 + c


def article_label(key: tuple[int, ...]) -> str:
    return "-".join(str(part) for part in key)


def soften(line: str) -> str:
    text = (
        line.replace("\u2019", "'")
        .replace("\u2018", "'")
        .replace("\u02bc", "'")
        .replace("`", "'")
    )
    text = LINK_RE.sub(r"\1", text)
    text = re.sub(r"<[^>]+>", " ", text)
    text = text.replace("\\", "")
    text = text.lower()
    text = re.sub(r"[^0-9a-zа-яіїєґ',\s]", " ", text)
    text = re.sub(r"(?<!\d),|,(?!\d)", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def window(tokens: list[str], start: int, end: int) -> str:
    return " ".join(tokens[start:end])


def classify_share(tokens: list[str], index: int) -> dict:
    word = tokens[index]
    if any(word.startswith(stem) for stem in SHARE_STEMS) and word not in SHARE_WORDS:
        raise ParseError(f"unclassified share word: {word}")
    num, den = SHARE_WORDS[word]
    before = tokens[max(0, index - 12) : index]
    after = tokens[index + 1 : index + 6]
    if "трьох" in before and "більше" in before:
        if (num, den) != (1, 2):
            raise ParseError(f"three-or-more share is {num}/{den}")
        return {
            "role": "order",
            "children": 3,
            "atLeast": True,
            "num": num,
            "den": den,
            "phrase": window(tokens, max(0, index - 6), index + 2),
        }
    if "двох" in before and any(token.startswith("діт") for token in before):
        if (num, den) != (1, 3):
            raise ParseError(f"two-child share is {num}/{den}")
        return {
            "role": "order",
            "children": 2,
            "atLeast": False,
            "num": num,
            "den": den,
            "phrase": window(tokens, max(0, index - 5), index + 1),
        }
    if "одну" in before or "одна" in before:
        if (num, den) != (1, 4):
            raise ParseError(f"one-child share is {num}/{den}")
        return {
            "role": "order",
            "children": 1,
            "atLeast": False,
            "num": num,
            "den": den,
            "phrase": window(tokens, max(0, index - 5), index + 1),
        }
    if (
        "перевищує" in before
        and (num, den) == (1, 2)
        and any(token.startswith(WAGE_STEM) for token in after)
    ):
        return {
            "role": "withholding",
            "children": None,
            "atLeast": False,
            "num": num,
            "den": den,
            "phrase": window(tokens, max(0, index - 2), index + 3),
        }
    raise ParseError(f"share word without a rule: {word}")


def subsistence_cap(tokens: list[str]) -> dict | None:
    for index, token in enumerate(tokens):
        if token != "більше" or index == 0 or tokens[index - 1] != "не":
            continue
        if index + 2 >= len(tokens):
            continue
        count = CAP_WORDS.get(tokens[index + 1])
        if count is None or not tokens[index + 2].startswith("прожитков"):
            continue
        return {
            "role": "subsistenceCap",
            "count": count,
            "phrase": window(tokens, index - 1, index + 4),
        }
    return None


def percent_of_minimum(soft: str) -> dict | None:
    if "відсотків прожиткового" not in soft:
        return None
    if soft.count(PERCENT_PHRASE) != 1:
        raise ParseError("percentage of the subsistence minimum is not the known phrase")
    roles = [role for marker, role in PERCENT_ROLES.items() if marker in soft]
    if len(roles) != 1:
        raise ParseError(f"percentage of the subsistence minimum has roles {roles}")
    return {"role": roles[0], "percent": 50, "phrase": PERCENT_PHRASE}


# Article 196: the penalty on overdue alimony and the interest on overdue extra costs.
PENALTY_PHRASES = {
    "одного відсотка суми несплачених аліментів за кожен день прострочення": ("dailyPenalty", 1, "percentPerDay"),
    "не більше 100 відсотків заборгованості": ("penaltyCap", 100, "percentOfDebt"),
    "три проценти річних із простроченої суми": ("annualInterest", 3, "percentPerYear"),
}
PENALTY_MARKERS = ("за кожен день прострочення", "відсотків заборгованості", "проценти річних")


def penalties_in(soft: str) -> list[dict]:
    found = [
        {"role": role, "count": count, "unit": unit, "phrase": phrase}
        for phrase, (role, count, unit) in PENALTY_PHRASES.items()
        if soft.count(phrase) == 1
    ]
    if sum(soft.count(marker) for marker in PENALTY_MARKERS) != len(found):
        raise ParseError("penalty wording is not the known phrase")
    return found


def shares_in(tokens: list[str]) -> tuple[list[dict], dict | None]:
    found = []
    for index, token in enumerate(tokens):
        if token in SHARE_WORDS or any(token.startswith(stem) for stem in SHARE_STEMS):
            found.append((index, classify_share(tokens, index)))
    cap = subsistence_cap(tokens)
    if not found and cap is not None:
        raise ParseError("subsistence cap without an earnings share")
    return found, cap


def base_record(article: dict, line_no: int, pos: int) -> dict:
    return {
        "article": article["article"],
        "key": list(article["key"]),
        "code": article["code"],
        "headingOrdinal": article["headingOrdinal"],
        "part": article["part"],
        "line": line_no,
        "excluded": article["excluded"],
        "pos": pos,
    }


def parse_line(tokens: list[str], article: dict, line_no: int) -> tuple[list[dict], list[dict]]:
    found, cap = shares_in(tokens)
    shares = []
    for pos, item in found:
        record = base_record(article, line_no, pos)
        record.update(item)
        shares.append(record)
    caps = []
    if cap is not None:
        record = base_record(article, line_no, 0)
        record.update(cap)
        caps.append(record)
    return shares, caps


def walk(lines: list[str]) -> dict:
    shares: list[dict] = []
    caps: list[dict] = []
    percents: list[dict] = []
    penalties: list[dict] = []
    article: dict | None = None
    seen: dict[tuple[int, ...], int] = defaultdict(int)
    headings = 0
    struck = False
    for line_no, line in enumerate(lines, 1):
        opening = "/\\*" in line
        closing = "\\*/" in line
        if line.lstrip().startswith(">"):
            if closing:
                struck = False
            continue
        heading = HEADING_RE.match(line)
        if heading:
            key = parse_key(heading.group(1))
            headings += 1
            seen[key] += 1
            article = {
                "article": article_label(key),
                "key": key,
                "code": code_of(key),
                "headingOrdinal": seen[key],
                "part": None,
                "excluded": "виключено" in heading.group(2).lower(),
            }
            struck = (struck or opening) and not closing
            continue
        if SECTION_RE.match(line):
            article = None
            struck = (struck or opening) and not closing
            continue
        inside = struck or opening
        struck = (struck or opening) and not closing
        if inside or article is None:
            continue
        part = PART_RE.match(line)
        if part:
            article["part"] = int(part.group(1))
        soft = soften(line)
        if not soft:
            continue
        try:
            line_shares, line_caps = parse_line(soft.split(), article, line_no)
        except ParseError as exc:
            raise ParseError(f"line {line_no} article {article['article']}: {exc}") from exc
        shares.extend(line_shares)
        caps.extend(line_caps)
        try:
            percent = percent_of_minimum(soft)
        except ParseError as exc:
            raise ParseError(f"line {line_no} article {article['article']}: {exc}") from exc
        try:
            line_penalties = penalties_in(soft)
        except ParseError as exc:
            raise ParseError(f"line {line_no} article {article['article']}: {exc}") from exc
        for item in line_penalties:
            record = base_record(article, line_no, 0)
            del record["pos"]
            record.update(item)
            penalties.append(record)
        if percent is not None:
            record = base_record(article, line_no, 0)
            del record["pos"]
            record.update(percent)
            record["unit"] = "percentOfSubsistenceMinimum"
            percents.append(record)
    if headings != EXPECTED_ARTICLES:
        raise ParseError(f"heading count {headings} != {EXPECTED_ARTICLES}")
    grouped: dict[tuple[int, int, str], list[dict]] = defaultdict(list)
    for record in shares:
        grouped[(record["code"], record["headingOrdinal"], record["role"])].append(record)
    for group in grouped.values():
        group.sort(key=lambda item: (item["line"], item["pos"]))
        for index, record in enumerate(group, 1):
            record["index"] = index
    return {
        "shares": shares,
        "caps": caps,
        "percents": percents,
        "penalties": penalties,
        "headings": headings,
    }


def git_head(path: Path) -> str:
    result = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    )
    return result.stdout.strip()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def skeleton_groups(skeleton: Path) -> dict[int, list[dict]]:
    data = json.loads((skeleton / "data" / "skeleton.json").read_text(encoding="utf-8"))
    act = next(item for item in data["acts"] if item["slug"] == NREG)
    if act["lean"] != "family":
        raise ParseError("skeleton lean name changed")
    if len(act["articles"]) != EXPECTED_ARTICLES:
        raise ParseError("skeleton article count changed")
    groups: dict[int, list[dict]] = defaultdict(list)
    for article in act["articles"]:
        groups[article["code"]].append(article)
    return groups


def check_against_skeleton(records: list[dict], groups: dict[int, list[dict]]) -> None:
    for record in records:
        group = groups.get(record["code"])
        if not group:
            raise ParseError(f"line {record['line']}: code {record['code']} is not a family-code article")
        ordinal = record["headingOrdinal"]
        if ordinal < 1 or ordinal > len(group):
            raise ParseError(f"line {record['line']}: heading ordinal {ordinal} for {record['code']}")
        article = group[ordinal - 1]
        if article["key"] != record["key"] or article["excluded"] != record["excluded"]:
            raise ParseError(f"line {record['line']}: article {record['article']} does not match the skeleton")


def export_share(record: dict) -> dict:
    return {
        "article": record["article"],
        "key": record["key"],
        "code": record["code"],
        "headingOrdinal": record["headingOrdinal"],
        "part": record["part"],
        "index": record["index"],
        "line": record["line"],
        "role": record["role"],
        "children": record["children"],
        "atLeast": record["atLeast"],
        "excluded": record["excluded"],
        "num": record["num"],
        "den": record["den"],
        "phrase": record["phrase"],
    }


def export_cap(record: dict) -> dict:
    return {
        "article": record["article"],
        "key": record["key"],
        "code": record["code"],
        "headingOrdinal": record["headingOrdinal"],
        "part": record["part"],
        "line": record["line"],
        "role": record["role"],
        "count": record["count"],
        "unit": "subsistenceMinimum",
        "perChild": True,
        "excluded": record["excluded"],
        "phrase": record["phrase"],
    }


def by_line(records: list[dict], line_no: int) -> list[dict]:
    return [record for record in records if record["line"] == line_no]


def check_corpus(data: dict) -> None:
    shares = data["shares"]
    caps = data["subsistenceCaps"]
    orders = [record for record in shares if record["role"] == "order"]
    withheld = [record for record in shares if record["role"] == "withholding"]
    if [(item["children"], item["atLeast"], item["num"], item["den"]) for item in orders] != [
        (1, False, 1, 4),
        (2, False, 1, 3),
        (3, True, 1, 2),
    ]:
        raise ParseError(f"order shares {orders}")
    if any(item["article"] != "183" or item["part"] != 5 or item["line"] != 3104 for item in orders):
        raise ParseError("order shares are not article 183 part 5 line 3104")
    if len(withheld) != 1:
        raise ParseError(f"withholding {withheld}")
    half = withheld[0]
    if (
        half["article"] != "187"
        or half["part"] != 3
        or half["line"] != 3167
        or half["num"] != 1
        or half["den"] != 2
        or half["children"] is not None
    ):
        raise ParseError(f"withholding {half}")
    if len(caps) != 1 or caps[0]["count"] != 10 or caps[0]["line"] != 3104 or not caps[0]["perChild"]:
        raise ParseError(f"cap {caps}")
    if data["counts"] != {"order": 3, "withholding": 1, "subsistenceCap": 1}:
        raise ParseError(f"counts {data['counts']}")
    for record in shares + caps:
        if record["line"] >= FINAL_LINE:
            raise ParseError("final provisions stayed under the last article")
        if record["num"] <= 0 or record["den"] <= 0 or math.gcd(record["num"], record["den"]) != 1:
            if record["role"] != "subsistenceCap":
                raise ParseError(f"line {record['line']}: fraction")
    for line_no in (3008, 3056, 3068, 3074, 3092, 3095, 3098, 3122, 3164, 3329, 3347, 4726, 4729):
        if by_line(shares, line_no) or by_line(caps, line_no):
            raise ParseError(f"line {line_no} is not an earnings share")


EXPECTED_PERCENTS = [
    ("181", 8, 3008, "stateAid", 50),
    ("182", 2, 3068, "floor", 50),
    ("184", 3, 3122, "fixedOrder", 50),
    ("272", 2, 4726, "relativesFloor", 50),
]


EXPECTED_PENALTIES = [
    ("196", 1, 3329, "dailyPenalty", 1),
    ("196", 1, 3329, "penaltyCap", 100),
    ("196", 4, 3347, "annualInterest", 3),
]


def check_penalties(penalties: list[dict]) -> None:
    found = [(r["article"], r["part"], r["line"], r["role"], r["count"]) for r in penalties]
    if found != EXPECTED_PENALTIES:
        raise ParseError(f"penalties {found}")


def emit_penalty(data: dict) -> list[str]:
    role = {record["role"]: record for record in data["penalties"]}
    daily, cap, annual = role["dailyPenalty"], role["penaltyCap"], role["annualInterest"]
    r, c, i = daily["count"], cap["count"], annual["count"]
    full = whole(c, r)
    year = whole(i, r)
    return [
        f"/-- Line {daily['line']}: the penalty per day of delay, in percent of the unpaid sum. -/",
        f"def dailyPenaltyPercent : Nat := {r}",
        "",
        f"/-- Line {cap['line']}: the penalty is at most so many percent of the debt. -/",
        f"def penaltyCapPercent : Nat := {c}",
        "",
        f"/-- Line {annual['line']}: interest per year on overdue extra costs, in percent. -/",
        f"def annualInterestPercent : Nat := {i}",
        "",
        "/-- For every debt and every number of days the penalty is not above the debt. -/",
        "theorem penalty_is_at_most_the_debt (D d : Nat) :",
        "    penaltyTimes100 dailyPenaltyPercent penaltyCapPercent D d ≤ 100 * D := by",
        f"  show min ({r} * (D * d)) ({c} * D) ≤ 100 * D",
        "  omega",
        "",
        f"/-- For every positive debt the cap is reached exactly from day {full}. -/",
        "theorem penalty_reaches_the_cap (D d : Nat) (hD : 0 < D) :",
        "    penaltyTimes100 dailyPenaltyPercent penaltyCapPercent D d =",
        f"      penaltyCapPercent * D ↔ {full} ≤ d := by",
        f"  show min ({r} * (D * d)) ({c} * D) = {c} * D ↔ {full} ≤ d",
        "  constructor",
        "  · intro h",
        f"    have h2 : D * {full} ≤ D * d := by omega",
        "    exact Nat.le_of_mul_le_mul_left h2 hD",
        "  · intro h",
        "    have := Nat.mul_le_mul_left D h",
        "    omega",
        "",
        "/-- For every debt the penalty never falls as days pass. -/",
        "theorem penalty_does_not_fall (D d : Nat) :",
        "    penaltyTimes100 dailyPenaltyPercent penaltyCapPercent D d ≤",
        "      penaltyTimes100 dailyPenaltyPercent penaltyCapPercent D (d + 1) := by",
        f"  show min ({r} * (D * d)) ({c} * D) ≤ min ({r} * (D * (d + 1))) ({c} * D)",
        "  have : D * d ≤ D * (d + 1) := Nat.mul_le_mul_left D (Nat.le_succ d)",
        "  omega",
        "",
        f"/-- For every sum: the penalty for {year} days equals a full year of the interest. -/",
        "theorem penalty_days_equal_a_year_of_interest (D : Nat) :",
        f"    penaltyTimes100 dailyPenaltyPercent penaltyCapPercent D {year} = annualInterestPercent * D := by",
        f"  show min ({r} * (D * {year})) ({c} * D) = {i} * D",
        "  omega",
        "",
    ]


def check_percents(percents: list[dict]) -> None:
    found = [(r["article"], r["part"], r["line"], r["role"], r["percent"]) for r in percents]
    if found != EXPECTED_PERCENTS:
        raise ParseError(f"percentages of the subsistence minimum {found}")


def whole(value: int, by: int) -> int:
    if value % by:
        raise ParseError(f"{value} is not a multiple of {by}")
    return value // by


def times(factor: int, term: str) -> str:
    return term if factor == 1 else f"{factor} * {term}"


def emit_amounts(data: dict) -> list[str]:
    cap = data["subsistenceCaps"][0]
    role = {record["role"]: record for record in data["subsistencePercents"]}
    floor, fixed = role["floor"], role["fixedOrder"]
    p, k = floor["percent"], cap["count"]
    return [
        f"/-- Line {cap['line']}: the order is capped at so many subsistence minimums per child. -/",
        f"def capMinimums : Nat := {k}",
        "",
        f"/-- Line {floor['line']}: the guaranteed minimum per child, in percent of the subsistence minimum. -/",
        f"def floorPercent : Nat := {p}",
        "",
        f"/-- Line {fixed['line']}: the order in a fixed sum, in percent of the subsistence minimum. -/",
        f"def fixedOrderPercent : Nat := {fixed['percent']}",
        "",
        "theorem fixed_order_is_the_floor : fixedOrderPercent = floorPercent := rfl",
        "",
        "/-- For every number of children and every subsistence minimum the floor is not above the cap. -/",
        "theorem floor_is_not_above_cap (n M : Nat) :",
        "    floorTimes100 floorPercent n M ≤ capTimes100 capMinimums n M := by",
        f"  show {p} * (n * M) ≤ 100 * {k} * (n * M)",
        "  omega",
        "",
        "/-- One child: the floor is above a quarter of earnings exactly below this many minimums. -/",
        "theorem floor_above_order_one (E M : Nat) :",
        f"    FloorAboveOrder floorPercent 1 E M ↔ E < {times(whole(p * 4, 100), 'M')} := by",
        f"  show 100 * (1 * E) < {p} * (1 * M) * 4 ↔ _",
        "  omega",
        "",
        "theorem floor_above_order_two (E M : Nat) :",
        f"    FloorAboveOrder floorPercent 2 E M ↔ E < {times(whole(p * 6, 100), 'M')} := by",
        f"  show 100 * (1 * E) < {p} * (2 * M) * 3 ↔ _",
        "  omega",
        "",
        "/-- From three children on the share stays one half while the floor grows with every child. -/",
        "theorem floor_above_order_from_three (n E M : Nat) (h : 3 ≤ n) :",
        f"    FloorAboveOrder floorPercent n E M ↔ E < {times(whole(p * 2, 100), '(n * M)')} := by",
        "  unfold FloorAboveOrder",
        "  rw [orderShare_from_three n h]",
        f"  show 100 * (1 * E) < {p} * (n * M) * 2 ↔ _",
        "  omega",
        "",
        "/-- For every earnings and every positive subsistence minimum: with more children",
        "than the earnings have units, the floor is above the half the order may take. -/",
        "theorem floor_passes_the_order_share (n E M : Nat) (h : 3 ≤ n) (hM : 0 < M) (hE : E < n) :",
        "    FloorAboveOrder floorPercent n E M :=",
        "  (floor_above_order_from_three n E M h).mpr",
        "    (Nat.lt_of_lt_of_le hE (Nat.le_mul_of_pos_right n hM))",
        "",
        "/-- With twice as many, the floor is above the whole earnings. -/",
        "theorem floor_passes_all_earnings (n E M : Nat) (hM : 0 < M) (hE : 2 * E < n) :",
        "    100 * E < floorTimes100 floorPercent n M := by",
        "  have := Nat.le_mul_of_pos_right n hM",
        f"  show 100 * E < {p} * (n * M)",
        "  omega",
        "",
        "/-- Where the cap, not the share, sets the order. -/",
        "theorem cap_below_order_one (E M : Nat) :",
        f"    CapBelowOrder capMinimums 1 E M ↔ {k * 4} * M < E := by",
        f"  show {k} * (1 * M) * 4 < 1 * E ↔ _",
        "  omega",
        "",
        "theorem cap_below_order_two (E M : Nat) :",
        f"    CapBelowOrder capMinimums 2 E M ↔ {k * 6} * M < E := by",
        f"  show {k} * (2 * M) * 3 < 1 * E ↔ _",
        "  omega",
        "",
        "theorem cap_below_order_from_three (n E M : Nat) (h : 3 ≤ n) :",
        f"    CapBelowOrder capMinimums n E M ↔ {k * 2} * (n * M) < E := by",
        "  unfold CapBelowOrder",
        "  rw [orderShare_from_three n h]",
        f"  show {k} * (n * M) * 2 < 1 * E ↔ _",
        "  omega",
        "",
    ]


def self_test() -> None:
    schedule = soften(
        "5\\. на одну дитину - однієї чверті, на двох дітей - однієї третини, "
        "на трьох і більше дітей - половини заробітку (доходу) платника аліментів, "
        "але не більше десяти прожиткових мінімумів на дитину"
    ).split()
    found, cap = shares_in(schedule)
    got = [(item["children"], item["num"], item["den"], item["atLeast"]) for _pos, item in found]
    if got != [(1, 1, 4, False), (2, 1, 3, False), (3, 1, 2, True)]:
        raise ParseError(f"schedule {got}")
    if cap is None or cap["count"] != 10:
        raise ParseError(f"cap {cap}")
    withholding = soften(
        "3\\. аліменти можуть бути відраховані і тоді, коли загальна сума перевищує "
        "половину заробітної плати, пенсії, стипендії"
    ).split()
    found, cap = shares_in(withholding)
    if cap is not None or len(found) != 1 or found[0][1]["role"] != "withholding":
        raise ParseError(f"withholding {found} {cap}")
    for phrase in (
        "не менше 50 відсотків прожиткового мінімуму для дитини",
        "аліменти стягуються за вирахуванням тієї рівної частки",
        "неустойки у розмірі одного відсотка суми несплачених аліментів",
    ):
        found, cap = shares_in(soften(phrase).split())
        if found or cap:
            raise ParseError(f"unexpected {phrase}: {found} {cap}")
    if code_of((183,)) != 1830000 or code_of((187,)) != 1870000:
        raise ParseError("code_of")


def counts_of(shares: list[dict], caps: list[dict]) -> dict[str, int]:
    return {
        "order": sum(1 for record in shares if record["role"] == "order"),
        "withholding": sum(1 for record in shares if record["role"] == "withholding"),
        "subsistenceCap": len(caps),
    }


def lean_bool(value: bool) -> str:
    return "true" if value else "false"


def lean_part(value: int | None) -> str:
    return "0" if value is None else str(value)


def emit_order(record: dict) -> str:
    fields = [
        f"code := {record['code']}",
        f"headingOrdinal := {record['headingOrdinal']}",
        f"part := {lean_part(record['part'])}",
        f"index := {record['index']}",
        f"line := {record['line']}",
        f"children := {record['children']}",
        f"atLeast := {lean_bool(record['atLeast'])}",
        f"share := {{ num := {record['num']}, den := {record['den']} }}",
        f"excluded := {lean_bool(record['excluded'])}",
    ]
    return "  { " + ", ".join(fields) + " },"


def emit_withholding(record: dict) -> str:
    fields = [
        f"code := {record['code']}",
        f"headingOrdinal := {record['headingOrdinal']}",
        f"part := {lean_part(record['part'])}",
        f"index := {record['index']}",
        f"line := {record['line']}",
        f"share := {{ num := {record['num']}, den := {record['den']} }}",
        f"excluded := {lean_bool(record['excluded'])}",
    ]
    return "  { " + ", ".join(fields) + " },"


def emit_list(name: str, element: str, rows: list[str]) -> list[str]:
    if not rows:
        return [f"def {name} : List {element} := []", ""]
    return [f"def {name} : List {element} := [", *rows, "]", ""]


def emit_lean(data: dict) -> str:
    orders = [record for record in data["shares"] if record["role"] == "order"]
    withheld = [record for record in data["shares"] if record["role"] == "withholding"]
    counts = data["counts"]
    lines = [
        "import FamilyAlimony.Basic",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 20000",
        "",
        "namespace FamilyAlimony.Generated",
        "",
        "open FamilyAlimony",
        "",
        f"/- Corpus commit `{data['corpusCommit']}`. -/",
        "",
    ]
    lines += emit_list("orderShares", "OrderShare", [emit_order(record) for record in orders])
    lines += emit_list("withholdingShares", "Withholding", [emit_withholding(record) for record in withheld])
    lines += [
        "theorem order_shares_ok : orderSharesOk orderShares = true := by decide",
        "theorem withholding_ok : withholdingOk withholdingShares = true := by decide",
        "",
        f"theorem order_share_count : orderShares.length = {counts['order']} := rfl",
        f"theorem withholding_count : withholdingShares.length = {counts['withholding']} := rfl",
        "",
        *emit_amounts(data),
        *emit_penalty(data),
        "end FamilyAlimony.Generated",
        "",
    ]
    return "\n".join(lines)


def build(corpus: Path, skeleton: Path) -> dict:
    self_test()
    if git_head(corpus) != CORPUS_COMMIT:
        raise SystemExit("source-of-truth HEAD is not the pinned commit")
    if git_head(skeleton) != SKELETON_COMMIT:
        raise SystemExit("skeleton HEAD is not the pinned commit")
    act = corpus / "acts" / NREG
    source_hash = sha256(act / "source.htm")
    meta = json.loads((act / "meta.json").read_text(encoding="utf-8"))
    if source_hash != SOURCE_SHA256 or meta["sha256"] != SOURCE_SHA256:
        raise SystemExit("Family Code source.htm hash does not match the pin")
    if meta["nreg"] != NREG or meta["edition_date"] != EDITION_DATE:
        raise SystemExit("Family Code meta.json does not match the pin")
    text_path = act / "text.md"
    parsed = walk(text_path.read_text(encoding="utf-8").splitlines())
    shares = [export_share(record) for record in parsed["shares"]]
    caps = [export_cap(record) for record in parsed["caps"]]
    percents = parsed["percents"]
    check_percents(percents)
    penalties = parsed["penalties"]
    check_penalties(penalties)
    check_against_skeleton(shares + caps + percents + penalties, skeleton_groups(skeleton))
    for record in caps:
        record["num"] = record["count"]
        record["den"] = 1
    data = {
        "corpusCommit": CORPUS_COMMIT,
        "skeletonCommit": SKELETON_COMMIT,
        "nreg": NREG,
        "editionDate": EDITION_DATE,
        "sourceSha256": SOURCE_SHA256,
        "textSha256": sha256(text_path),
        "articleCount": parsed["headings"],
        "shares": shares,
        "subsistenceCaps": caps,
        "subsistencePercents": percents,
        "penalties": penalties,
    }
    data["counts"] = counts_of(shares, caps)
    check_corpus(data)
    for record in caps:
        del record["num"]
        del record["den"]
    return data


def write_outputs(data: dict) -> None:
    data_path = ROOT / "data" / "alimony.json"
    lean_path = ROOT / "FamilyAlimony" / "Generated.lean"
    data_path.parent.mkdir(parents=True, exist_ok=True)
    data_path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lean_path.parent.mkdir(parents=True, exist_ok=True)
    lean_path.write_text(emit_lean(data), encoding="utf-8")


def main() -> None:
    corpus = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CORPUS
    skeleton = Path(sys.argv[2]) if len(sys.argv) > 2 else DEFAULT_SKELETON
    data = build(corpus, skeleton)
    write_outputs(data)
    print(data["counts"])
    for record in data["shares"]:
        print(
            f"L{record['line']} art {record['article']} p{record['part']} "
            f"{record['role']} children={record['children']} {record['num']}/{record['den']} "
            f"atLeast={record['atLeast']} {record['phrase']}"
        )
    for record in data["subsistenceCaps"]:
        print(
            f"L{record['line']} art {record['article']} p{record['part']} "
            f"cap {record['count']} {record['phrase']}"
        )
    for record in data["penalties"]:
        print(f"L{record['line']} art {record['article']} p{record['part']} {record['role']} {record['count']} {record['unit']}")
    for record in data["subsistencePercents"]:
        print(f"L{record['line']} art {record['article']} p{record['part']} {record['role']} {record['percent']}%")


if __name__ == "__main__":
    main()
