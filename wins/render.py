#!/usr/bin/env python3
"""Check wins/ledger.tsv and write WINS.md, wins/wins.json and the count on the front page.

  python3 wins/render.py           check the ledger, rewrite WINS.md, wins/wins.json and the README count
  python3 wins/render.py --check   check only; fail if any of the three is out of date
"""
import json, os, re, sys
from collections import Counter
from datetime import date

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KINDS = ["Proof", "Partial", "Certified computation", "Computation", "Search bound"]
ICON = {"Proof": "✅", "Partial": "🧩", "Certified computation": "🧾",
        "Computation": "🔢", "Search bound": "🔍"}
REPO = "https://github.com/VibesCode/VibesCode-Math/blob/main/"
COLS = ["date", "field", "id", "kind", "folder", "tokens", "new", "checked", "idea", "speedup"]

def fail(msg):
    print("ledger: " + msg); sys.exit(1)

def load():
    rows, seen = [], set()
    with open(os.path.join(ROOT, "wins", "ledger.tsv"), encoding="utf-8") as f:
        lines = [l.rstrip("\n") for l in f if l.strip() and not l.startswith("#")]
    if lines[0].split("\t") != COLS:
        fail("header must be: " + " ".join(COLS))
    for n, line in enumerate(lines[1:], 2):
        p = line.split("\t")
        if len(p) == len(COLS) - 2:
            p += ["", ""]  # idea and speedup are optional
        elif len(p) == len(COLS) - 1:
            p += [""]
        if len(p) != len(COLS):
            fail(f"line {n}: {len(p)} fields, expected {len(COLS)}")
        r = dict(zip(COLS, (x.strip() for x in p)))
        try:
            date.fromisoformat(r["date"])
        except ValueError:
            fail(f"line {n}: bad date {r['date']!r}")
        if not re.fullmatch(r"[A-Z][A-Za-z ]*", r["field"]):
            fail(f"line {n}: field {r['field']!r} must be a capitalised name like Mathematics")
        if r["kind"] not in KINDS:
            fail(f"line {n}: kind {r['kind']!r} not one of {KINDS}")
        if not os.path.isfile(os.path.join(ROOT, r["folder"], "RESULT.md")):
            fail(f"line {n}: {r['folder']}/RESULT.md does not exist")
        if not (re.fullmatch(r"[0-9.]+[kM]( shared)?", r["tokens"]) or r["tokens"] == "not recorded"):
            fail(f"line {n}: tokens {r['tokens']!r} must be a measured figure like 12.3M, '12.3M shared', or 'not recorded'")
        if not r["id"] or not r["new"].endswith("."):
            fail(f"line {n}: id must be set and 'new' must be one full sentence")
        for k in ("idea", "speedup"):
            if r[k] and not r[k].endswith("."):
                fail(f"line {n}: {k} must be one full sentence or empty")
        if not r["checked"].endswith("."):
            fail(f"line {n}: 'checked' must say in one sentence what checks the claim")
        if r["id"] in seen:
            fail(f"line {n}: duplicate id {r['id']!r}")
        seen.add(r["id"])
        rows.append(r)
    dates = [r["date"] for r in rows]
    if dates != sorted(dates):
        fail("lines must be in date order")
    return rows

def cell(r):
    s = r["new"] + f"<br>*Checked by:* {r['checked']}"
    if r["idea"]:
        s += f"<br>*Idea:* {r['idea']}"
    if r["speedup"]:
        s += f"<br>*Speed-up, measured:* {r['speedup']}"
    return s

def wins_md(rows):
    c = Counter(r["kind"] for r in rows)
    out = ["# Every result, by date", "",
           f"**{len(rows)} results** so far: " +
           ", ".join(f"{c[k]} {k.lower()}" for k in KINDS if c[k]) + ".", "",
           "By field: " + ", ".join(f"{f} {m}" for f, m in sorted(Counter(r["field"] for r in rows).items())) + ".", "",
           "Each line links to the folder with the code, the logs and the write-up. "
           "The labels mean the same as on the [front page](README.md#how-to-read-the-labels). "
           "Token figures are measured, from [TOKENS.md](TOKENS.md); \"shared\" means one figure covers several lines. "
           "Where a line has an *Idea*, it is the key step in one sentence; a *Speed-up* appears only where it was measured against a plain method that gave the same answers. "
           "The same list, for programs and websites, is in [wins/wins.json](wins/wins.json).", ""]
    for d in sorted({r["date"] for r in rows}, reverse=True):
        day = [r for r in rows if r["date"] == d]
        out += [f"## {d} ({len(day)})", "", "| Result | Field | What is new | Kind | Tokens |", "| --- | --- | --- | --- | --- |"]
        for r in day:
            out.append(f"| [{r['id']}]({r['folder']}/RESULT.md) | {r['field']} | {cell(r)} | {ICON[r['kind']]} {r['kind']} | {r['tokens']} |")
        out.append("")
    out.append("*This page is generated from [wins/ledger.tsv](wins/ledger.tsv) by `python3 wins/render.py`.*")
    return "\n".join(out) + "\n"

def wins_json(rows):
    by = lambda key: dict(sorted(Counter(r[key] for r in rows).items()))
    data = {
        "total": len(rows),
        "latest": rows[-1]["date"],
        "by_field": by("field"),
        "by_kind": {k: v for k, v in ((k, by("kind").get(k, 0)) for k in KINDS) if v},
        "by_date": by("date"),
        "wins": [{"date": r["date"], "field": r["field"], "title": r["id"], "kind": r["kind"],
                  "summary": r["new"], "checked_by": r["checked"], "link": REPO + r["folder"] + "/RESULT.md",
                  "idea": r["idea"] or None, "speedup": r["speedup"] or None,
                  "tokens": r["tokens"]} for r in rows],
    }
    return json.dumps(data, ensure_ascii=False, indent=1) + "\n"

def readme(text, rows):
    n = len(rows)
    text = re.sub(r"badge/results-\d+-", f"badge/results-{n}-", text)
    line = (f"<!-- wins-count -->\n**{n} results so far**, the latest on {rows[-1]['date']}. "
            f"Every one, by date, is in [WINS.md](WINS.md).\n<!-- /wins-count -->")
    new, k = re.subn(r"<!-- wins-count -->.*?<!-- /wins-count -->", line, text, flags=re.S)
    if k != 1:
        fail("README needs exactly one <!-- wins-count --> ... <!-- /wins-count --> block")
    return new

def section(text, title):
    m = re.search(r"^## " + re.escape(title) + r"\n(.*?)(?=^## )", text, flags=re.S | re.M)
    if not m:
        fail(f"README has no '## {title}' section")
    return m.group(1)

def surfaces(rows, readme_text):
    """Every ledger line must show up on every page that lists results."""
    tokens = open(os.path.join(ROOT, "TOKENS.md"), encoding="utf-8").read()
    glance, claims = section(readme_text, "Results at a glance"), section(readme_text, "Full claims")
    cost = section(readme_text, "What each result cost to find")
    glance_rows = [l for l in glance.split("\n") if l.startswith("| [")]
    if len(glance_rows) != len(rows):
        fail(f"'Results at a glance' has {len(glance_rows)} rows, the ledger has {len(rows)}")
    claim_rows = [l for l in claims.split("\n") if l.startswith("| [")]
    if len(claim_rows) != len(rows):
        fail(f"'Full claims' has {len(claim_rows)} rows, the ledger has {len(rows)}")
    n_claimed = sum(int(x) for x in re.findall(r"</b> \((\d+)\)</summary>", claims))
    if n_claimed != len(rows):
        fail(f"the 'Full claims' section headers add up to {n_claimed}, the ledger has {len(rows)}")
    for r in rows:
        link = f"]({r['folder']}/RESULT.md)"
        if link not in glance:
            fail(f"{r['id']}: {r['folder']} missing from 'Results at a glance'")
        if link not in claims:
            fail(f"{r['id']}: {r['folder']} missing from 'Full claims'")
        if r["tokens"] != "not recorded":
            fig = r["tokens"].split()[0]
            if f"| {fig} |" not in tokens:
                fail(f"{r['id']}: token figure {fig} not in TOKENS.md")
            if f"**{fig}**" not in cost:
                fail(f"{r['id']}: token figure {fig} not in the README cost table")

def main():
    rows = load()
    wp, rp = os.path.join(ROOT, "WINS.md"), os.path.join(ROOT, "README.md")
    jp = os.path.join(ROOT, "wins", "wins.json")
    want_w, want_j = wins_md(rows), wins_json(rows)
    old_r = open(rp, encoding="utf-8").read()
    want_r = readme(old_r, rows)
    surfaces(rows, want_r)
    if "--check" in sys.argv:
        have_w = open(wp, encoding="utf-8").read() if os.path.exists(wp) else ""
        have_j = open(jp, encoding="utf-8").read() if os.path.exists(jp) else ""
        if have_w != want_w or have_j != want_j or old_r != want_r:
            fail("WINS.md, wins/wins.json or the README count is out of date; run python3 wins/render.py")
        print(f"ledger: {len(rows)} results, WINS.md, wins.json and README count up to date")
        return
    open(wp, "w", encoding="utf-8").write(want_w)
    open(jp, "w", encoding="utf-8").write(want_j)
    open(rp, "w", encoding="utf-8").write(want_r)
    print(f"ledger: {len(rows)} results written")

main()
