#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build the on-site readers for the papers whose Markdown lives in papers/.

For each paper in ``PAPERS``, converts ``papers/<slug>/paper.md`` (the source
the PDF is typeset from) into ``docs/paper/<slug>/index.html`` using
``scripts/paper_reader_template.html``. The Markdown dialect, citation
resolution and inline rules follow the PDF build exactly, so the reader and the
PDF carry the same text, numbering and references. Math is left in ``$...$`` /
``$$...$$`` delimiters for KaTeX 0.16.22 auto-render in the browser.

Usage:
    python3 -I -B scripts/build_paper_reader.py [--paper SLUG] [--check]

Without ``--paper`` every reader is built. ``--check`` rebuilds in memory and
exits non-zero if a committed reader differs. Pure Python stdlib; no network.
"""

from __future__ import annotations

import argparse
import hashlib
import html
from pathlib import Path
import re
import sys

REPO = Path(__file__).resolve().parent.parent
TEMPLATE = REPO / "scripts" / "paper_reader_template.html"
SITE = "https://moissanite-labs.github.io/interp/"

ARROW = ('<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" '
         'stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M7 17 17 7"/><path d="M8 7h9v9"/></svg>')


def ext_button(href: str, label: str) -> str:
    return '<a class="btn" href="%s" rel="noopener">\n        %s\n        %s\n      </a>' % (href, ARROW, label)


# One entry per paper. "links" are the extra header buttons after Download PDF;
# "status" is an optional muted label (no link) shown after them.
PAPERS = {
    "every-denoiser-scan-cycle": {
        "pdf": "every-denoiser-scan-cycle.pdf",
        "kicker": "Preprint v1",
        "links": [("https://github.com/Moissanite-Labs/diffusion", "Diffusion repository")],
        "status": "alphaXiv: v2 pending",
    },
    "value-brake-bit-allocation": {
        "pdf": "value-brake-bit-allocation-qwen25.pdf",
        "kicker": "Version 3",
        "links": [("https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25", "Read on alphaXiv")],
        "status": "",
    },
}

# set per paper by configure()
SRC = OUT = REPO
CONF: dict = {}
SLUG = ""


def configure(slug: str) -> None:
    global SRC, OUT, CONF, SLUG
    SLUG, CONF = slug, PAPERS[slug]
    SRC = REPO / "papers" / slug
    OUT = REPO / "docs" / "paper" / slug


class BuildError(RuntimeError):
    pass


def need(cond: bool, msg: str) -> None:
    if not cond:
        raise BuildError(msg)


# ---------------------------------------------------------------- inline rules (same as the PDF build)

CITE_RE = re.compile(r"\[([A-Za-z_][A-Za-z0-9_]*(?:,\s*[A-Za-z_][A-Za-z0-9_]*)*)\]")
URL_RE = re.compile(r"https?://[^\s<>\"]+")


def parse_references(lines: list[str]) -> tuple[dict[str, int], list[tuple[str, str]]]:
    refs: list[tuple[str, str]] = []
    in_refs = False
    for ln in lines:
        if ln.strip() == "## References":
            in_refs = True
            continue
        if in_refs:
            m = re.match(r"^- \[([A-Za-z0-9_]+)\]\s*(.*)$", ln.strip())
            if m:
                refs.append((m.group(1), m.group(2)))
    need(len(refs) > 0, "no references parsed")
    keys = [k for k, _ in refs]
    need(len(set(keys)) == len(keys), "duplicate reference keys")
    return {k: i + 1 for i, (k, _) in enumerate(refs)}, refs


def linkify(seg: str) -> str:
    def sub(m: re.Match) -> str:
        url = m.group(0)
        tail = ""
        while url and url[-1] in ".,;:":
            tail = url[-1] + tail
            url = url[:-1]
        return '<a href="%s" rel="noopener">%s</a>%s' % (url, url, tail)
    return URL_RE.sub(sub, seg)


def inline(text: str, key2num: dict[str, int], used: set[str]) -> str:
    out = []
    parts = text.split("`")
    for i, part in enumerate(parts):
        if i % 2 == 1:
            out.append("<code>%s</code>" % html.escape(part))
            continue
        seg = html.escape(part, quote=False)
        seg = linkify(seg)

        def cite_sub(m: re.Match) -> str:
            keys = [k.strip() for k in m.group(1).split(",")]
            if all(k in key2num for k in keys):
                used.update(keys)
                links = ", ".join('<a href="#ref-%s">%d</a>' % (k, key2num[k]) for k in keys)
                return '<span class="cite">[%s]</span>' % links
            return m.group(0)

        seg = CITE_RE.sub(cite_sub, seg)
        seg = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", seg)
        seg = re.sub(r"\*([^*\n]+)\*", r"<em>\1</em>", seg)
        out.append(seg)
    return "".join(out)


def parse_table(block: list[str]) -> tuple[list[str], list[str], list[list[str]]]:
    rows = [[c.strip() for c in ln.strip().strip("|").split("|")] for ln in block if ln.strip().startswith("|")]
    need(len(rows) >= 2, "table with header and separator")
    header, sep, body = rows[0], rows[1], rows[2:]
    need(all(re.match(r"^:?-{2,}:?$", c.replace(" ", "")) for c in sep), "table separator row")
    aligns = []
    for c in sep:
        c = c.replace(" ", "")
        aligns.append("center" if c.startswith(":") and c.endswith(":") else "right" if c.endswith(":") else "left")
    for row in body:
        need(len(row) == len(header), "table row width")
    return header, aligns, body


def plain(s: str) -> str:
    s = re.sub(r"<[^>]+>", "", s)
    return html.unescape(re.sub(r"\s+", " ", s)).strip()


def first_sentences(text: str, limit: int = 300) -> str:
    out = ""
    for s in re.split(r"(?<=\.)\s+", text):
        if len(out) + len(s) + 1 > limit:
            break
        out = (out + " " + s).strip()
    return out or text[:limit]


def slug(s: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-")


# ---------------------------------------------------------------- figures

def svg_meta(name: str) -> tuple[int, int, str]:
    raw = (SRC / name).read_bytes()
    pub = OUT / name
    need(pub.is_file(), "published figure missing: %s" % pub.relative_to(REPO))
    need(pub.read_bytes() == raw, "published figure differs from source: %s" % name)
    txt = raw.decode("utf-8")
    m = re.search(r'<svg[^>]*\bwidth="(\d+)"[^>]*\bheight="(\d+)"', txt)
    need(m is not None, "svg size: %s" % name)
    t = re.search(r"<text[^>]*>([^<]+)</text>", txt)
    title = html.unescape(t.group(1)).strip() if t else ""
    return int(m.group(1)), int(m.group(2)), title


# ---------------------------------------------------------------- body conversion

def convert(md: str) -> dict[str, str]:
    lines = md.split("\n")
    key2num, refs = parse_references(lines)
    used: set[str] = set()
    il = lambda t: inline(t, key2num, used)

    title = author = note = ""
    abstract: list[str] = []
    body: list[str] = []
    toc: list[tuple[int, str, str, str]] = []
    open_levels: list[int] = []
    in_abstract = False
    in_theorem = False
    n_tab = n_fig = 0
    i, n = 0, len(lines)

    def emit(s: str) -> None:
        (abstract if in_abstract else body).append(s)

    def close_theorem() -> None:
        nonlocal in_theorem
        if in_theorem:
            body.append("</div>")
            in_theorem = False

    def close_to(level: int) -> None:
        close_theorem()
        while open_levels and open_levels[-1] >= level:
            open_levels.pop()
            body.append("</section>")

    while i < n:
        s = lines[i].strip()
        if not s:
            i += 1
            continue
        if s.startswith("# ") and not title:
            title = s[2:].strip()
            i += 1
            continue
        if title and not author and "·" in s and not body and not abstract:
            author = s
            i += 1
            continue
        if author and not note and not body and not abstract and re.match(r"^\*[^*].*[^*]\*$", s):
            # italic version note between the author line and the abstract; shown in the page header
            note = il(s[1:-1])
            i += 1
            continue
        if s.startswith("## "):
            head = s[3:].strip()
            in_abstract = False
            if head == "Abstract":
                in_abstract = True
                i += 1
                continue
            close_to(1)
            if head == "References":
                break
            m = re.match(r"^(\d+)\.\s+(.*)$", head) or re.match(r"^Appendix ([A-Z])\.\s+(.*)$", head)
            if m:
                num, text = m.group(1), m.group(2)
                sid = ("sec-" if num.isdigit() else "app-") + num.lower()
                kind = "" if num.isdigit() else "Appendix "
            else:
                num, text, sid, kind = "", head, slug(head), ""
            secn = '<span class="secn">%s%s</span>' % (kind, num) if num else ""
            body.append('<section id="%s" class="level1"><h2 class="sec">%s%s</h2>' % (sid, secn, il(text)))
            open_levels.append(1)
            toc.append((1, sid, num, il(text)))
            i += 1
            continue
        if s.startswith("### "):
            close_to(2)
            head = s[4:].strip()
            m = re.match(r"^(\d+\.\d+)\s+(.*)$", head)
            need(m is not None, "unnumbered subsection: %s" % head)
            num, text = m.group(1), m.group(2)
            sid = "sec-" + num.replace(".", "-")
            body.append('<section id="%s" class="level2"><h3 class="sec"><span class="secn">%s</span>%s</h3>' % (sid, num, il(text)))
            open_levels.append(2)
            toc.append((2, sid, num, il(text)))
            i += 1
            continue
        m = re.match(r"^!\[Figure (\d+): (.*)\]\(([^)]+)\)$", s)
        if m:
            close_theorem()
            num, cap, path = m.group(1), m.group(2), m.group(3)
            n_fig += 1
            need(int(num) == n_fig, "figure numbering")
            w, h, ftitle = svg_meta(path)
            alt = html.escape("Figure %s: %s" % (num, ftitle or plain(il(cap))), quote=True)
            body.append(
                '<figure class="fig" id="fig-%s"><a class="figlink" href="%s" aria-label="Open Figure %s at full size">'
                '<img src="%s" width="%d" height="%d" alt="%s" loading="lazy" decoding="async"></a>'
                '<figcaption><b>FIGURE %s</b>%s</figcaption></figure>' % (num, path, num, path, w, h, alt, num, il(cap))
            )
            i += 1
            continue
        if s.startswith("|"):
            close_theorem()
            block = []
            while i < n and lines[i].strip().startswith("|"):
                block.append(lines[i])
                i += 1
            header, aligns, rows = parse_table(block)
            j = i
            while j < n and not lines[j].strip():
                j += 1
            cm = re.match(r"^Table (\d+)\.\s*(.*)$", lines[j].strip()) if j < n else None
            if cm is not None:
                n_tab += 1
                need(int(cm.group(1)) == n_tab, "table numbering")
                i = j + 1
                t = ['<figure class="tbl" id="tab-%d"><figcaption><b>TABLE %d</b>%s</figcaption><div class="tscroll" tabindex="0" role="region" aria-label="Table %d"><table>'
                     % (n_tab, n_tab, il(cm.group(2)), n_tab)]
            else:
                # the PDF prints uncaptioned tables without a number; so does the reader
                t = ['<figure class="tbl"><div class="tscroll" tabindex="0" role="region" aria-label="Table"><table>']
            t.append("<thead><tr>")
            for c, a in zip(header, aligns):
                t.append('<th class="a-%s">%s</th>' % (a, il(c)))
            t.append("</tr></thead><tbody>")
            for row in rows:
                t.append("<tr>" + "".join('<td class="a-%s">%s</td>' % (a, il(c)) for c, a in zip(row, aligns)) + "</tr>")
            t.append("</tbody></table></div></figure>")
            body.append("".join(t))
            continue
        if s.startswith("$$"):
            buf = [s]
            while not buf[-1].rstrip().endswith("$$") or len(buf[-1].rstrip()) <= 2:
                i += 1
                need(i < n, "unterminated display math")
                buf.append(lines[i].strip())
                if buf[-1].endswith("$$") and len(buf) > 1:
                    break
            i += 1
            emit('<div class="mathd">%s</div>' % html.escape("\n".join(buf), quote=False))
            continue
        if re.match(r"^\*\*(Theorem|Proposition) \d", s):
            close_theorem()
            kind = "theorem" if s.startswith("**Theorem") else "proposition"
            body.append('<div class="%s">' % kind)
            body.append("<p>%s</p>" % il(s))
            in_theorem = True
            i += 1
            continue
        if s.startswith("*Proof.*"):
            close_theorem()
            body.append('<div class="proof"><p>%s</p></div>' % il(s))
            i += 1
            continue
        buf = [s]
        i += 1
        while i < n and lines[i].strip() and not lines[i].strip().startswith(("#", "|", "!", "$$", "- [")):
            buf.append(lines[i].strip())
            i += 1
        emit("<p>%s</p>" % il(" ".join(buf)))
    close_to(1)

    need(bool(title) and bool(author) and bool(abstract), "title, author line or abstract missing")
    n_fig_src = len(re.findall(r"^!\[Figure \d+: ", md, flags=re.M))
    need(n_tab > 0 and n_fig > 0 and n_fig == n_fig_src, "expected tables and every source figure in the reader")
    unused = [k for k in key2num if k not in used]

    ref_items = ['          <li id="ref-%s"><span class="k">[%d]</span><span class="t">%s</span></li>' % (k, key2num[k], il(t)) for k, t in refs]

    toc_h = ["<ol>"]
    open_sub = False
    for level, sid, num, text in toc:
        label = re.sub(r'<span class="cite">.*?</span>', "", text)
        label = re.sub(r"</?a\b[^>]*>", "", label).strip()
        nlabel = num if num else "·"
        if level == 1:
            if open_sub:
                toc_h.append("</ol></li>")
                open_sub = False
            elif len(toc_h) > 1:
                toc_h.append("</li>")
            toc_h.append('<li><a href="#%s"><span class="n">%s</span><span>%s</span></a>' % (sid, nlabel, label))
        else:
            if not open_sub:
                toc_h.append("<ol>")
                open_sub = True
            toc_h.append('<li><a href="#%s"><span class="n">%s</span><span>%s</span></a></li>' % (sid, nlabel, label))
    toc_h.append("</ol></li>" if open_sub else "</li>")
    toc_h.append('<li><a href="#references"><span class="n">·</span><span>References</span></a></li></ol>')

    aparts = [p.strip() for p in author.replace("**", "").split("·")]
    need(len(aparts) == 3, "author line should read name · affiliation · date")
    abstract_plain = plain(" ".join(abstract))
    return {
        "TITLE": il(title),
        "TITLE_PLAIN": html.escape(plain(il(title)), quote=True),
        "AUTHOR": html.escape(aparts[0]),
        "AFFIL": html.escape(aparts[1]),
        "DATE": html.escape(aparts[2]),
        "NOTE": '<p class="vnote">%s</p>' % note if note else "",
        "ABSTRACT": "\n        ".join(abstract),
        "BODY": "\n".join(body),
        "TOC": "\n".join(toc_h),
        "REFS": "\n".join(ref_items),
        "NREFS": str(len(refs)),
        "NTABLES": str(n_tab),
        "DESCRIPTION": html.escape(first_sentences(abstract_plain), quote=True),
        "_UNUSED": ",".join(unused),
    }


def pdf_pages(raw: bytes) -> int:
    counts = [int(c) for c in re.findall(rb"/Type\s*/Pages\b[^>]*?/Count\s+(\d+)", raw)]
    counts += [int(c) for c in re.findall(rb"/Count\s+(\d+)[^>]*?/Type\s*/Pages\b", raw)]
    if not counts:
        counts = [int(c) for c in re.findall(rb"/Count\s+(\d+)", raw)]
    need(bool(counts), "could not read PDF page count")
    return max(counts)


def build() -> str:
    md = (SRC / "paper.md").read_text(encoding="utf-8")
    fields = convert(md)
    unused = fields.pop("_UNUSED")
    if unused:
        sys.stderr.write("note: references listed but not cited in the text: %s\n" % unused)
    pdf_name = CONF["pdf"]
    pdf = (OUT / pdf_name).read_bytes()
    need(pdf.startswith(b"%PDF-"), "PDF framing")
    src_hash = hashlib.sha256(md.encode("utf-8")).hexdigest()
    links = [ext_button(href, label) for href, label in CONF["links"]]
    if CONF["status"]:
        links.append('<span class="pstatus">%s</span>' % html.escape(CONF["status"]))
    fields.update(
        SITE=SITE,
        PAGE_URL=SITE + "paper/%s/" % SLUG,
        SOURCE_DIR="papers/" + SLUG,
        SOURCE_URL="https://github.com/Moissanite-Labs/interp/tree/main/papers/" + SLUG,
        KICKER=html.escape(CONF["kicker"]),
        LINKS="\n      ".join(links),
        PDF_NAME=pdf_name,
        PDF_SIZE="%.1f MB" % (len(pdf) / 1e6) if len(pdf) >= 1e6 else "%d KB" % round(len(pdf) / 1e3),
        PAGES=str(pdf_pages(pdf)),
        PDF_SHA="sha256 " + hashlib.sha256(pdf).hexdigest()[:12],
        SOURCE_SHA="sha256 " + src_hash[:12],
    )
    page = TEMPLATE.read_text(encoding="utf-8")
    for k, v in fields.items():
        page = page.replace("{{" + k + "}}", v)
    left = re.findall(r"\{\{[A-Z_]+\}\}", page)
    need(not left, "unfilled template fields: %s" % sorted(set(left)))
    return page


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--paper", choices=sorted(PAPERS), help="build one paper (default: all)")
    ap.add_argument("--check", action="store_true", help="fail if a committed reader is stale")
    args = ap.parse_args()
    rc = 0
    for slug in [args.paper] if args.paper else list(PAPERS):
        configure(slug)
        page = build()
        target = OUT / "index.html"
        if args.check:
            current = target.read_text(encoding="utf-8") if target.is_file() else ""
            if current != page:
                sys.stderr.write("error: %s is stale; rerun scripts/build_paper_reader.py\n" % target.relative_to(REPO))
                rc = 1
            else:
                sys.stdout.write("ok: %s is current\n" % target.relative_to(REPO))
            continue
        target.write_text(page, encoding="utf-8", newline="\n")
        sys.stdout.write("wrote %s (%d bytes)\n" % (target.relative_to(REPO), len(page.encode("utf-8"))))
    return rc


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BuildError as exc:
        sys.stderr.write("error: %s\n" % exc)
        sys.exit(1)
