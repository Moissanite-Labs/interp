#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Build the sleep-consolidation paper's PDF and its on-site HTML reader.

Compiles ``main.tex`` with pdflatex + bibtex (fixed SOURCE_DATE_EPOCH, so the
PDF is reproducible), then converts the same source with pandoc into
``docs/paper/sleep-consolidation-resolvent/index.html`` using ``scripts/paper_page_template.html``.

Numbering in the reader is taken from LaTeX's own ``main.aux`` and the
bibliography from BibTeX's ``main.bbl``, so sections, tables, theorems and
citation numbers match the PDF exactly.

Usage:
    python3 scripts/build_paper_site.py [--src DIR] [--out DIR]

Also writes ``cover.jpg``, the first page at 720 px wide, for the papers index.

Requires pdflatex, bibtex, pdfinfo, pdftoppm and pandoc (3.1 or later) on PATH.
"""

from __future__ import annotations

import argparse
import hashlib
import html
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parent.parent
SITE = "https://moissanite-labs.github.io/interp/"
ALPHAXIV = "https://www.alphaxiv.org/overview/2612.sleep-consolidation-woodbury-tikhonov-filteringv1"
SOURCE_URL = "https://github.com/Moissanite-Labs/interp/tree/main/papers/sleep-consolidation-resolvent"
PDF_NAME = "sleep-consolidation-resolvent.pdf"
THEOREM_KINDS = ("theorem", "proposition", "corollary", "definition", "remark")


class BuildError(RuntimeError):
    pass


def run(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> str:
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, errors="replace")
    if proc.returncode != 0:
        tail = "\n".join((proc.stdout + proc.stderr).splitlines()[-30:])
        raise BuildError(f"{' '.join(cmd)} failed ({proc.returncode}):\n{tail}")
    return proc.stdout


def balanced(s: str, i: int) -> tuple[str, int]:
    """Return the contents of the brace group opening at s[i] and the index after it."""
    if s[i] != "{":
        raise BuildError(f"expected '{{' at offset {i}")
    depth = 0
    for j in range(i, len(s)):
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1 : j], j + 1
    raise BuildError("unbalanced braces")


# ---------------------------------------------------------------- LaTeX build

def compile_pdf(work: Path) -> None:
    env = dict(os.environ, SOURCE_DATE_EPOCH="0", FORCE_SOURCE_DATE="1", TZ="UTC")
    latex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "main.tex"]
    run(latex, work, env)
    run(["bibtex", "main"], work, env)
    run(latex, work, env)
    run(latex, work, env)


def read_aux(work: Path) -> tuple[dict[str, str], dict[str, int]]:
    labels: dict[str, str] = {}
    cites: dict[str, int] = {}
    for line in (work / "main.aux").read_text(encoding="utf-8", errors="replace").splitlines():
        if line.startswith("\\newlabel{"):
            key, k = balanced(line, len("\\newlabel"))
            outer, _ = balanced(line, k)
            num, _ = balanced(outer, 0)
            labels[key] = num
        elif line.startswith("\\bibcite{"):
            key, k = balanced(line, len("\\bibcite"))
            num, _ = balanced(line, k)
            cites[key] = int(num)
    return labels, cites


def read_bbl(work: Path) -> list[tuple[str, str]]:
    text = (work / "main.bbl").read_text(encoding="utf-8")
    body = text.split("\\begin{thebibliography}", 1)[1].split("\\end{thebibliography}", 1)[0]
    entries = []
    for chunk in body.split("\\bibitem")[1:]:
        key, k = balanced(chunk, chunk.index("{"))
        entries.append((key, chunk[k:].replace("\\newblock", " ").strip()))
    return entries


# ---------------------------------------------------------------- pandoc

def pandoc(tex: str, work: Path) -> str:
    src = work / "_pandoc.tex"
    src.write_text(tex, encoding="utf-8")
    return run(["pandoc", src.name, "-f", "latex", "-t", "html5", "--katex", "--section-divs", "--wrap=none"], work)


def preamble_defs(tex: str) -> str:
    keep = [ln for ln in tex.splitlines() if ln.startswith(("\\newtheorem", "\\DeclareMathOperator"))]
    return "\n".join(keep)


def tabularx_to_tabular(tex: str) -> str:
    out, pos = [], 0
    pat = re.compile(r"\\begin\{tabularx\}\{\\textwidth\}")
    for m in pat.finditer(tex):
        spec, end = balanced(tex, m.end())
        spec = re.sub(r"@\{\}", "", spec)
        spec = re.sub(r"[Pp]\{[^}]*\}", "l", spec)
        spec = spec.replace("L", "l").replace("X", "l")
        out.append(tex[pos : m.start()] + "\\begin{tabular}{" + spec + "}")
        pos = end
    out.append(tex[pos:])
    return "".join(out).replace("\\end{tabularx}", "\\end{tabular}")


def plain(s: str) -> str:
    """Strip HTML tags and math spans down to readable text."""
    s = re.sub(r"<[^>]+>", "", s)
    return html.unescape(re.sub(r"\s+", " ", s)).strip()


def convert(tex: str, work: Path, labels: dict[str, str], cites: dict[str, int], entries: list[tuple[str, str]]) -> dict[str, str]:
    title_raw, _ = balanced(tex, tex.index("\\title") + len("\\title"))
    m = re.match(r"\s*\\textbf\{(.*?):?\}\s*\\\\\s*\\large\s*(.*)$", title_raw, re.S)
    if not m:
        raise BuildError("unexpected \\title layout")
    title, subtitle = m.group(1).rstrip(":"), m.group(2).strip()
    author_raw, _ = balanced(tex, tex.index("\\author") + len("\\author"))
    author, affil = [p.strip() for p in re.split(r"\\\\\s*\\small", author_raw)]
    date, _ = balanced(tex, tex.index("\\date") + len("\\date"))

    defs = preamble_defs(tex)
    wrap = lambda body: "\\documentclass{article}\n" + defs + "\n\\begin{document}\n" + body + "\n\\end{document}\n"
    tl = pandoc(wrap(title + "\n\n" + subtitle + "\n\n" + affil + "\n\n" + date), work)
    tparts = re.findall(r"<p>(.*?)</p>", tl, re.S)
    if len(tparts) != 4:
        raise BuildError("could not convert title block")
    title_h, subtitle_h, affil_h, date_h = tparts

    body = tex.split("\\maketitle", 1)[1].split("\\bibliographystyle", 1)[0]
    abstract = body.split("\\begin{abstract}", 1)[1].split("\\end{abstract}", 1)[0]
    body = body.split("\\end{abstract}", 1)[1]
    body = tabularx_to_tabular(body)

    abstract_h = pandoc(wrap(abstract), work)
    body_h = pandoc(wrap(body), work)

    # Bibliography: convert all entries in one pass, split on markers.
    marked = "\n\n".join(f"ZZBIB{i}ZZ {txt}" for i, (_, txt) in enumerate(entries))
    bib_h = pandoc(wrap(marked), work)
    bib_parts = re.split(r"ZZBIB(\d+)ZZ", bib_h)
    texts: dict[int, str] = {}
    for i in range(1, len(bib_parts), 2):
        t = bib_parts[i + 1]
        t = re.sub(r"^\s*", "", t)
        t = re.sub(r"\s*</p>\s*(<p>)?\s*$", "", t)
        texts[int(bib_parts[i])] = t.strip()
    if len(texts) != len(entries):
        raise BuildError("bibliography conversion lost entries")
    refs = []
    for i, (key, _) in enumerate(entries):
        n = cites.get(key, i + 1)
        refs.append(f'          <li id="ref-{key}"><span class="k">[{n}]</span><span class="t">{texts[i]}</span></li>')

    def fix(h: str) -> str:
        # citations -> numbered links, in the order written (as plain.bst prints them)
        def cite(m: re.Match) -> str:
            keys = m.group(1).split()
            links = ", ".join(f'<a href="#ref-{k}">{cites[k]}</a>' for k in keys if k in cites)
            missing = [k for k in keys if k not in cites]
            if missing:
                raise BuildError(f"unresolved citation(s): {missing}")
            return f'<span class="cite">[{links}]</span>'
        h = re.sub(r'<span class="citation" data-cites="([^"]*)">.*?</span>', cite, h, flags=re.S)
        # cross-references -> LaTeX numbers
        def ref(m: re.Match) -> str:
            key = html.unescape(m.group(1))
            if key not in labels:
                raise BuildError(f"unresolved reference: {key}")
            return f'<a href="#{m.group(1)}" class="xref">{labels[key]}</a>'
        h = re.sub(r'<a href="#([^"]+)"[^>]*data-reference-type="ref"[^>]*>.*?</a>', ref, h, flags=re.S)
        return h

    abstract_h = fix(abstract_h)
    body_h = fix(body_h)

    # Section numbering, heading levels, theorem and table numbering.
    toc: list[tuple[int, str, str, str]] = []
    counters = {"sec": 0, "sub": 0, "thm": 0, "tab": 0}
    out = []
    pos = 0
    token = re.compile(
        r'<section id="([^"]+)" class="level(\d)">\s*<h\d>(.*?)</h\d>'
        r'|<div id="([^"]*)" class="(' + "|".join(THEOREM_KINDS) + r')">\s*<p><strong>(\w+) \d+</strong>'
        r'|<div class="(' + "|".join(THEOREM_KINDS) + r')">\s*<p><strong>(\w+) \d+</strong>'
        r'|(?:<div id="([^"]+)">\s*)?<table>\s*<caption>(.*?)</caption>',
        re.S,
    )
    for m in token.finditer(body_h):
        out.append(body_h[pos : m.start()])
        pos = m.end()
        if m.group(1):
            sid, level, text = m.group(1), int(m.group(2)), m.group(3)
            if level == 1:
                counters["sec"] += 1
                counters["sub"] = 0
                counters["thm"] = 0
                num = str(counters["sec"])
                out.append(f'<section id="{sid}" class="level1"><h2 class="sec"><span class="secn">{num}</span>{text}</h2>')
            elif level == 2:
                counters["sub"] += 1
                num = f'{counters["sec"]}.{counters["sub"]}'
                out.append(f'<section id="{sid}" class="level2"><h3 class="sec"><span class="secn">{num}</span>{text}</h3>')
            else:
                num = ""
                out.append(f'<section id="{sid}" class="level{level}"><h4>{text}</h4>')
            if level <= 2:
                toc.append((level, sid, num, text))
                lab = labels.get(sid)
                if lab is not None and lab != num:
                    raise BuildError(f"section numbering drift at {sid}: {num} vs {lab}")
        elif m.group(5) or m.group(7):
            kind = m.group(5) or m.group(7)
            name = m.group(6) or m.group(8)
            tid = m.group(4) or ""
            counters["thm"] += 1
            num = f'{counters["sec"]}.{counters["thm"]}'
            lab = labels.get(tid) if tid else None
            if lab is not None and lab != num:
                raise BuildError(f"theorem numbering drift at {tid}: {num} vs {lab}")
            idattr = f' id="{tid}"' if tid else ""
            out.append(f'<div{idattr} class="{kind}">\n<p><strong>{name} {num}</strong>')
        else:
            counters["tab"] += 1
            tid, cap = m.group(9), m.group(10)
            num = str(counters["tab"])
            lab = labels.get(tid) if tid else None
            if lab is not None and lab != num:
                raise BuildError(f"table numbering drift at {tid}: {num} vs {lab}")
            idattr = f' id="{tid}"' if tid else ""
            out.append(f'<figure class="tbl"{idattr}><figcaption><b>TABLE {num}</b>{cap}</figcaption><div class="tscroll"><table>')
    out.append(body_h[pos:])
    body_h = "".join(out)
    # Every table in the paper is labelled, so pandoc wraps each in <div id=...>;
    # that opening div was consumed above and its closing div now closes .tscroll.
    closes = len(re.findall(r"</table>\s*</div>", body_h))
    if closes != counters["tab"] or counters["tab"] != sum(1 for k in labels if k.startswith("tab:")):
        raise BuildError(f"table structure mismatch: {counters['tab']} tables, {closes} wrappers")
    body_h = re.sub(r"</table>\s*</div>", "</table></div></figure>", body_h)

    # Table of contents
    toc_h = ["<ol>"]
    open_sub = False
    for level, sid, num, text in toc:
        label = toc_label(text)
        if level == 1:
            if open_sub:
                toc_h.append("</ol></li>")
                open_sub = False
            elif len(toc_h) > 1:
                toc_h.append("</li>")
            toc_h.append(f'<li><a href="#{sid}"><span class="n">{num}</span><span>{label}</span></a>')
        else:
            if not open_sub:
                toc_h.append("<ol>")
                open_sub = True
            toc_h.append(f'<li><a href="#{sid}"><span class="n">{num}</span><span>{label}</span></a></li>')
    toc_h.append("</ol></li>" if open_sub else "</li>")
    toc_h.append('<li><a href="#references"><span class="n">·</span><span>References</span></a></li></ol>')

    return {
        "TITLE": title_h.strip(),
        "SUBTITLE": subtitle_h.strip(),
        "TITLE_PLAIN": plain(title_h) + ": " + plain(subtitle_h),
        "AUTHOR": html.escape(author),
        "AFFIL": affil_h.strip(),
        "DATE": plain(date_h),
        "ABSTRACT": abstract_h.strip(),
        "BODY": body_h.strip(),
        "TOC": "\n".join(toc_h),
        "REFS": "\n".join(refs),
        "NREFS": str(len(entries)),
        "DESCRIPTION": html.escape(first_sentences(plain(abstract_h)), quote=True),
    }


def toc_label(h: str) -> str:
    """Heading HTML for the contents list: keep math and code, drop links and citations."""
    h = re.sub(r'<span class="cite">.*?</span>', "", h, flags=re.S)
    h = re.sub(r"</?a\b[^>]*>", "", h)
    return h.strip()


def first_sentences(text: str, limit: int = 300) -> str:
    out = ""
    for s in re.split(r"(?<=\.)\s+", text):
        if len(out) + len(s) + 1 > limit:
            break
        out = (out + " " + s).strip()
    return out or text[:limit]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--src", type=Path, default=REPO / "papers" / "sleep-consolidation-resolvent")
    ap.add_argument("--out", type=Path, default=REPO / "docs" / "paper" / "sleep-consolidation-resolvent")
    ap.add_argument("--template", type=Path, default=REPO / "scripts" / "paper_page_template.html")
    args = ap.parse_args()

    for tool in ("pdflatex", "bibtex", "pdfinfo", "pdftoppm", "pandoc"):
        if shutil.which(tool) is None:
            print(f"error: {tool} not found on PATH", file=sys.stderr)
            return 2
    if not (args.src / "main.tex").is_file():
        print(f"error: {args.src / 'main.tex'} not found", file=sys.stderr)
        return 2

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in ("main.tex", "references.bib"):
            shutil.copyfile(args.src / name, work / name)
        tex = (work / "main.tex").read_text(encoding="utf-8")
        compile_pdf(work)
        labels, cites = read_aux(work)
        entries = read_bbl(work)
        fields = convert(tex, work, labels, cites, entries)

        pdf = (work / "main.pdf").read_bytes()
        info = run(["pdfinfo", "main.pdf"], work)
        pages = re.search(r"^Pages:\s+(\d+)", info, re.M)
        if pages is None:
            raise BuildError("pdfinfo reported no page count")

        src_hash = hashlib.sha256((args.src / "main.tex").read_bytes() + (args.src / "references.bib").read_bytes()).hexdigest()
        fields.update(
            SITE=SITE,
            ALPHAXIV=ALPHAXIV,
            SOURCE_URL=SOURCE_URL,
            PDF_NAME=PDF_NAME,
            PDF_SIZE=f"{len(pdf) / 1e6:.1f} MB" if len(pdf) >= 1e6 else f"{round(len(pdf) / 1e3)} KB",
            PAGES=pages.group(1),
            CITATION_DATE=fields["DATE"],
            SOURCE_SHA="sha256 " + src_hash[:12],
        )
        page = args.template.read_text(encoding="utf-8")
        for k, v in fields.items():
            page = page.replace("{{" + k + "}}", v)
        left = re.findall(r"\{\{[A-Z_]+\}\}", page)
        if left:
            raise BuildError(f"unfilled template fields: {sorted(set(left))}")

        run(["pdftoppm", "-jpeg", "-jpegopt", "quality=82", "-f", "1", "-l", "1", "-scale-to-x", "720", "-scale-to-y", "-1", "-singlefile", "main.pdf", "cover"], work)

        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / PDF_NAME).write_bytes(pdf)
        shutil.copyfile(work / "cover.jpg", args.out / "cover.jpg")
        (args.out / "index.html").write_text(page, encoding="utf-8")
    print(f"wrote {args.out / 'index.html'} and {args.out / PDF_NAME} ({pages.group(1)} pages, {len(pdf)} bytes)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BuildError as exc:
        print(f"error: {exc}", file=sys.stderr)
        sys.exit(1)
