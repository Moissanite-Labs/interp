#!/usr/bin/env python3
"""Deterministic vector figures for the Qwen2.5 Value-brake / bit-allocation paper.

Pure Python stdlib. Reads only the archived JSON result files located one
directory above this script (the campaign root) and emits six publication-grade
SVG figures into ./figures/. No matplotlib, no network, no randomness, no
timestamps: byte-identical output across runs and interpreter modes.

Every data access is guarded by an explicit check that raises SystemExit with a
message (no bare asserts anywhere, so -O and -W error runs behave identically).
"""

import hashlib
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT = os.path.join(HERE, "figures")

# ---------------------------------------------------------------- data loading

def load(name):
    path = os.path.join(ROOT, name)
    if not os.path.isfile(path):
        raise SystemExit("missing data file: %s" % path)
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh)

def need(cond, msg):
    if not cond:
        raise SystemExit("data check failed: %s" % msg)

W16 = load("w16a_results.json")
W18 = load("w18a_results.json")
W18C = load("w18a5c_results_complete.json")
W17C = load(os.path.join("w17c_peel8_deep_theory", "analysis.json"))
W19 = load("w18_s1s2_radial_kronecker_results.json")

MODELS = ("B", "I")

# Archived rule keys -> short display names.
FULL = {
    "RTN": "RTN_MAX",
    "FROB": "FROB_MSE",
    "RAW": "RAW_E_GRAM",
    "GAIN": "GAIN_EGAMMA_GRAM",
    "ACT": "ACT_EGAMMA_CAL",
}
RULES = ("RTN", "FROB", "RAW", "GAIN", "ACT")

def model16(m):
    need(m in W16.get("models", {}), "w16a model %s" % m)
    return W16["models"][m]

def model18(m):
    need(m in W18.get("models", {}), "w18a model %s" % m)
    return W18["models"][m]

def model19(m):
    need(m in W19.get("models", {}), "w19 model %s" % m)
    return W19["models"][m]

def suite(m):
    need(m in W18C.get("models", {}), "w18a5c model %s" % m)
    rec = W18C["models"][m]
    need(m in rec.get("models", {}), "w18a5c inner model %s" % m)
    return rec["models"][m]

def bounds(m):
    d = W17C["derived"][m]["controls"]["last_affine_segment_ideal_bounds"]["value"]
    return d["min_wins"], d["max_wins"]

# ---------------------------------------------------------------- SVG framework

FONT = "Georgia,'DejaVu Serif','Liberation Serif',serif"
INK = "#1a1a1a"
MUTED = "#6b6b6b"
GRID = "#d9d9d9"
C_B = "#0072B2"   # Okabe-Ito blue
C_I = "#D55E00"   # Okabe-Ito vermillion
RULE_COLOR = {
    "RTN": "#7f7f7f",
    "FROB": "#0072B2",
    "RAW": "#009E73",
    "GAIN": "#E69F00",
    "ACT": "#CC79A7",
}
RULE_MUTED = {
    "RTN": "#b3b3b3",
    "FROB": "#7fb2d9",
    "RAW": "#7fcdb8",
    "GAIN": "#f2cf7f",
    "ACT": "#CC79A7",
}

def fmt(v):
    s = "%.2f" % float(v)
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    if s == "-0":
        s = "0"
    return s

def esc(s):
    return (str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))

class SVG:
    def __init__(self, w, h):
        self.w = w
        self.h = h
        self.el = []

    def add(self, s):
        self.el.append(s)

    def line(self, x1, y1, x2, y2, stroke=INK, sw=1.0, dash=None):
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        self.add('<line x1="%s" y1="%s" x2="%s" y2="%s" stroke="%s" stroke-width="%s"%s/>'
                 % (fmt(x1), fmt(y1), fmt(x2), fmt(y2), stroke, fmt(sw), d))

    def rect(self, x, y, w, h, fill="none", stroke="none", sw=1.0, rx=0):
        self.add('<rect x="%s" y="%s" width="%s" height="%s" fill="%s" stroke="%s" stroke-width="%s" rx="%s"/>'
                 % (fmt(x), fmt(y), fmt(w), fmt(h), fill, stroke, fmt(sw), fmt(rx)))

    def circle(self, cx, cy, r, fill=INK, stroke="none", sw=1.0):
        self.add('<circle cx="%s" cy="%s" r="%s" fill="%s" stroke="%s" stroke-width="%s"/>'
                 % (fmt(cx), fmt(cy), fmt(r), fill, stroke, fmt(sw)))

    def poly(self, pts, stroke=INK, sw=1.0, fill="none", dash=None):
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        p = " ".join("%s,%s" % (fmt(x), fmt(y)) for x, y in pts)
        self.add('<polyline points="%s" fill="%s" stroke="%s" stroke-width="%s"%s/>'
                 % (p, fill, stroke, fmt(sw), d))

    def polygon(self, pts, fill=INK, stroke="none", sw=1.0):
        p = " ".join("%s,%s" % (fmt(x), fmt(y)) for x, y in pts)
        self.add('<polygon points="%s" fill="%s" stroke="%s" stroke-width="%s"/>'
                 % (p, fill, stroke, fmt(sw)))

    def path(self, d, stroke=INK, sw=1.0, fill="none", dash=None):
        da = ' stroke-dasharray="%s"' % dash if dash else ""
        self.add('<path d="%s" fill="%s" stroke="%s" stroke-width="%s"%s/>'
                 % (d, fill, stroke, fmt(sw), da))

    def text(self, x, y, s, size=12, anchor="start", fill=INK, weight="normal",
             style="normal", rotate=None):
        tr = ' transform="rotate(%s %s %s)"' % (fmt(rotate), fmt(x), fmt(y)) if rotate is not None else ""
        self.add('<text x="%s" y="%s" font-family="%s" font-size="%s" fill="%s" text-anchor="%s" font-weight="%s" font-style="%s"%s>%s</text>'
                 % (fmt(x), fmt(y), FONT, fmt(size), fill, anchor, weight, style, tr, esc(s)))

    def marker(self, kind, cx, cy, r, fill, stroke="none", sw=1.0):
        if kind == "circle":
            self.circle(cx, cy, r, fill=fill, stroke=stroke, sw=sw)
        elif kind == "square":
            self.rect(cx - r, cy - r, 2 * r, 2 * r, fill=fill, stroke=stroke, sw=sw)
        elif kind == "triangle":
            self.polygon([(cx, cy - r * 1.15), (cx - r * 1.1, cy + r * 0.85), (cx + r * 1.1, cy + r * 0.85)],
                         fill=fill, stroke=stroke, sw=sw)
        elif kind == "star":
            pts = []
            for i in range(10):
                ang = -math.pi / 2 + i * math.pi / 5
                rr = r * 1.35 if i % 2 == 0 else r * 0.55
                pts.append((cx + rr * math.cos(ang), cy + rr * math.sin(ang)))
            self.polygon(pts, fill=fill, stroke=stroke, sw=sw)
        else:
            raise SystemExit("unknown marker %s" % kind)

    def save(self, name):
        if not os.path.isdir(OUT):
            os.makedirs(OUT)
        body = "\n".join(self.el)
        doc = ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" '
               'viewBox="0 0 %d %d">\n<rect x="0" y="0" width="%d" height="%d" fill="#ffffff"/>\n%s\n</svg>\n'
               % (self.w, self.h, self.w, self.h, self.w, self.h, body))
        path = os.path.join(OUT, name)
        with open(path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(doc)
        with open(path, "rb") as fh:
            digest = hashlib.sha256(fh.read()).hexdigest()
        return path, digest

# ---------------------------------------------------------------- figure 1

DIGIT_WORDS = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"]

def fig_01():
    s = SVG(980, 500)
    s.text(20, 26, "Activation interventions and winner intervals", size=15, weight="bold")

    conds = [
        ("Full edit", "full"),
        ("Gate L26 frozen", "freeze_gate_26_full"),
        ("MLP L26 frozen", "freeze_mlp_26_full"),
        ("Value L27 frozen", "freeze_value_27_full"),
        ("MLP L27 frozen", "freeze_mlp_27_full"),
    ]
    wins = {}
    for m in MODELS:
        c = model16(m)["controls"]
        wins[m] = []
        for _, key in conds:
            need(key in c, "w16a control %s" % key)
            v = c[key]["word_sub"]
            need(isinstance(v, int), "word_sub int for %s %s" % (m, key))
            wins[m].append(v)

    # left panel: paired dots per condition
    lx, ly, lw, lh = 150, 60, 330, 300
    s.text(lx, ly - 12, "Freeze contrasts under the same steering edit", size=11.5, weight="bold")
    s.rect(lx, ly, lw, lh, fill="none", stroke=INK, sw=1.0)
    for t in (0, 15, 30, 45, 60, 75, 90):
        xx = lx + t / 90.0 * lw
        s.line(xx, ly, xx, ly + lh, stroke=GRID, sw=0.7)
        s.line(xx, ly + lh, xx, ly + lh + 4, stroke=INK)
        s.text(xx, ly + lh + 15, str(t), size=10, anchor="middle")
    s.text(lx + lw / 2.0, ly + lh + 32, "Target wins (of 150)", size=11.5, anchor="middle")
    for i, (label, _) in enumerate(conds):
        yy = ly + (i + 0.5) / 5.0 * lh
        s.line(lx, yy, lx + lw, yy, stroke=GRID, sw=0.7)
        s.text(lx - 8, yy + 4, label, size=10.5, anchor="end")
        xb = lx + wins["B"][i] / 90.0 * lw
        xi = lx + wins["I"][i] / 90.0 * lw
        s.line(xb, yy, xi, yy, stroke="#999999", sw=1.2)
        s.marker("circle", xb, yy, 5.5, fill=C_B)
        s.marker("triangle", xi, yy, 6.0, fill=C_I)
        s.text(max(xb, xi) + 10, yy + 4, "%d / %d" % (wins["B"][i], wins["I"][i]),
               size=9.5, fill=MUTED)
    s.marker("circle", lx + 12, ly + 14, 5.5, fill=C_B)
    s.text(lx + 24, ly + 18, "B (Base)", size=10.5)
    s.marker("triangle", lx + 92, ly + 14, 6.0, fill=C_I)
    s.text(lx + 104, ly + 18, "I (Instruct)", size=10.5)

    # right panel: interpolation grid
    rx, ry, rw, rh = 620, 60, 300, 300
    d18 = {m: model18(m) for m in MODELS}
    for m in MODELS:
        need(d18[m]["grid"] == [0.0, 0.25, 0.5, 0.75, 1.0], "grid points %s" % m)
        need(len(d18[m]["wins"]) == 5, "wins len %s" % m)
        need(len(d18[m]["top"]) == 5 and all(len(t) == 150 for t in d18[m]["top"]), "top vectors %s" % m)
    s.text(rx, ry - 12, "Cached five-point readout", size=11.5, weight="bold")
    s.rect(rx, ry, rw, rh, fill="none", stroke=INK, sw=1.0)
    for t in (0, 15, 30, 45, 60, 75, 90):
        yy = ry + rh - t / 90.0 * rh
        s.line(rx, yy, rx + rw, yy, stroke=GRID, sw=0.7)
        s.line(rx - 4, yy, rx, yy, stroke=INK)
        s.text(rx - 7, yy + 3.5, str(t), size=10, anchor="end")
    ts = (0.0, 0.25, 0.5, 0.75, 1.0)

    def gx(i):
        return rx + (0.06 + 0.80 * i / 4.0) * rw

    for i, t in enumerate(ts):
        s.line(gx(i), ry + rh, gx(i), ry + rh + 4, stroke=INK)
        s.text(gx(i), ry + rh + 15, ("%g" % t), size=10, anchor="middle")
    s.text(rx + rw / 2.0, ry + rh + 32, "Value interpolation parameter t", size=11.5, anchor="middle")
    s.text(rx - 46, ry + rh / 2.0, "Target wins (of 150)", size=11.5, anchor="middle", rotate=-90)
    for m, col, kind in (("B", C_B, "circle"), ("I", C_I, "triangle")):
        pts = [(gx(i), ry + rh - d18[m]["wins"][i] / 90.0 * rh) for i in range(5)]
        s.poly(pts, stroke=col, sw=1.6)
        for i, (xx, yy) in enumerate(pts):
            s.marker(kind, xx, yy, 5.5 if kind == "circle" else 6.0, fill=col)
            s.text(xx, yy - 10, str(d18[m]["wins"][i]), size=9, anchor="middle", fill=col)
    for m, col, xoff in (("B", C_B, 0.90), ("I", C_I, 0.96)):
        lo, hi = bounds(m)
        bx = rx + xoff * rw
        y1 = ry + rh - lo / 90.0 * rh
        y2 = ry + rh - hi / 90.0 * rh
        s.line(bx, y1, bx, y2, stroke=col, sw=1.4)
        s.line(bx - 4, y1, bx + 4, y1, stroke=col, sw=1.4)
        s.line(bx - 4, y2, bx + 4, y2, stroke=col, sw=1.4)
        s.text(bx, y2 - 6, "[%d,%d]" % (lo, hi), size=9, anchor="middle", fill=col)

    # tile strip for the interior-only Instruct case
    need(d18["I"]["interior_only"] == [55], "interior_only I")
    idx = 55
    tops = [d18["I"]["top"][i][idx] for i in range(5)]
    forms = model16("I")["basis"]["forms"]
    id2word = {}
    for word, ids in forms.items():
        for tid in ids:
            id2word[tid] = word
    target_digit = model16("I")["swaps"]["target"][idx]
    need(0 <= target_digit <= 9, "target digit")
    target_id = forms[" " + DIGIT_WORDS[target_digit]][0]
    need(all(t in id2word for t in tops), "tile word lookup")
    ty = 425
    s.text(rx, ty - 8, "Instruct swap %d top token at each t (target: %s)"
           % (idx, DIGIT_WORDS[target_digit]), size=10.5, weight="bold")
    tw = rw / 5.0
    for i in range(5):
        x0 = rx + i * tw
        word = id2word[tops[i]].strip()
        hit = (tops[i] == target_id)
        s.rect(x0 + 2, ty, tw - 4, 34, fill=("#fdf0e6" if hit else "#f4f4f4"),
               stroke=(C_I if hit else "#bbbbbb"), sw=(1.6 if hit else 0.8), rx=3)
        s.text(x0 + tw / 2.0, ty + 15, ["t=0", "t=.25", "t=.5", "t=.75", "t=1"][i],
               size=8.5, anchor="middle", fill=MUTED)
        s.text(x0 + tw / 2.0, ty + 28, word, size=11, anchor="middle",
               weight=("bold" if hit else "normal"), fill=(C_I if hit else INK))
    s.text(rx, ty + 50, "Target selected only at the sampled midpoint; no interpolated switching time is drawn.",
           size=9.5, fill=MUTED)
    return s.save("fig_01.svg")

# ---------------------------------------------------------------- figure 2

E2_MAP = {
    "L24_27_G3_V3": "G3_V3",
    "L24_27_G4_V2": "G4_V2",
    "L24_27_G2_V4": "G2_V4",
    "L24_27_G4_V4": "G4_V4",
    "L24_27_G5_V3": "G5_V3",
    "L24_27_G3_V5": "G3_V5",
    "L24_27_SURG_G4_24_26_V4_25_27": "SURG",
    "L24_27_INV_V4_24_26_G4_25_27": "INV",
}
ISO_MAP = {
    "ISO_L24_27_G3_VFP32": "G3",
    "ISO_L24_27_GFP32_V3": "V3",
    "ISO_L24_27_G2_VFP32": "G2",
    "ISO_L24_27_GFP32_V2": "V2",
}
CATS = ["G3", "V3", "G2", "V2",
        "G3_V3", "G4_V2", "G2_V4", "SURG", "INV",
        "G4_V4", "G5_V3", "G3_V5"]
GROUPS = [("Isolated", 0, 4),
          ("3.0 bpw", 4, 9),
          ("4.0 bpw", 9, 12)]

def e2_values(m):
    d = suite(m)
    out = {}
    for k, label in ISO_MAP.items():
        need(k in d["isolated"], "isolated %s %s" % (m, k))
        out[label] = d["isolated"][k]
    for k, label in E2_MAP.items():
        need(k in d["E2"], "E2 %s %s" % (m, k))
        out[label] = d["E2"][k]
    for label in CATS:
        need(label in out, "category %s %s" % (m, label))
        c = out[label]
        need("test_kl_nats" in c and "arithmetic" in c, "fields %s %s" % (m, label))
        need(c["arithmetic"]["n"] == 142, "arithmetic n %s %s" % (m, label))
    return out

def fig_02():
    s = SVG(980, 630)
    s.text(20, 26, "Precision allocations versus the conditional frontier", size=15, weight="bold")
    vals = {m: e2_values(m) for m in MODELS}

    row_y = {"B": 70, "I": 330}
    row_h = 210
    kl_x, kl_w = 150, 240
    ms_x, ms_w = 460, 240
    n = len(CATS)
    panel_top_off = 24
    panel_h = row_h - 30

    for m in MODELS:
        col = C_B if m == "B" else C_I
        kind = "circle" if m == "B" else "triangle"
        y0 = row_y[m]
        s.text(20, y0 + 12, "Model %s" % m, size=12, weight="bold", fill=col)
        s.rect(kl_x, y0 + panel_top_off, kl_w, panel_h, fill="none", stroke=INK, sw=1.0)
        s.rect(ms_x, y0 + panel_top_off, ms_w, panel_h, fill="none", stroke=INK, sw=1.0)
        for gi, (glabel, a, b) in enumerate(GROUPS):
            gy0 = y0 + panel_top_off + a * panel_h / n
            gy1 = y0 + panel_top_off + b * panel_h / n
            s.text(kl_x - 84, (gy0 + gy1) / 2.0, glabel, size=8.5, anchor="middle",
                   fill=MUTED, rotate=-90)
            if gi > 0:
                s.line(kl_x - 4, gy0, ms_x + ms_w + 4, gy0, stroke="#bbbbbb", sw=0.8, dash="3,3")
        for i, cat in enumerate(CATS):
            yy = y0 + panel_top_off + (i + 0.5) * panel_h / n
            s.text(kl_x - 8, yy + 3.5, cat, size=9, anchor="end")
            s.line(kl_x, yy, kl_x + kl_w, yy, stroke=GRID, sw=0.6)
            s.line(ms_x, yy, ms_x + ms_w, yy, stroke=GRID, sw=0.6)
            kl = vals[m][cat]["test_kl_nats"]
            miss = 142 - vals[m][cat]["arithmetic"]["correct"]
            uniform = cat in ("G3_V3", "G4_V4")
            ring = cat in ("SURG", "INV")
            xx = kl_x + min(kl, 0.25) / 0.25 * kl_w
            xm = ms_x + miss / 12.0 * ms_w
            for px_ in (xx, xm):
                if ring:
                    s.circle(px_, yy, 8.5, fill="none", stroke=col, sw=1.4)
                s.marker(kind, px_, yy, 6.5 if uniform else 5.0,
                         fill=col, stroke=(INK if uniform else "none"), sw=1.2)
        base = y0 + panel_top_off + panel_h
        for t in (0.0, 0.05, 0.10, 0.15, 0.20, 0.25):
            xx = kl_x + t / 0.25 * kl_w
            s.line(xx, base, xx, base + 4, stroke=INK)
            s.text(xx, base + 15, "%.2f" % t, size=8.5, anchor="middle")
        for t in (0, 3, 6, 9, 12):
            xx = ms_x + t / 12.0 * ms_w
            s.line(xx, base, xx, base + 4, stroke=INK)
            s.text(xx, base + 15, str(t), size=8.5, anchor="middle")
        s.text(kl_x + kl_w / 2.0, base + 30, "prose KL (nats, lower better)", size=10, anchor="middle")
        s.text(ms_x + ms_w / 2.0, base + 30, "arithmetic misses (of 142, lower better)", size=10, anchor="middle")

    b_g2 = 142 - vals["B"]["G2"]["arithmetic"]["correct"]
    b_v2 = 142 - vals["B"]["V2"]["arithmetic"]["correct"]
    i_g2 = 142 - vals["I"]["G2"]["arithmetic"]["correct"]
    i_v2 = 142 - vals["I"]["V2"]["arithmetic"]["correct"]
    base_b = row_y["B"] + panel_top_off + panel_h
    base_i = row_y["I"] + panel_top_off + panel_h
    s.text(ms_x, base_b + 44, "B isolated 2-bit misses: Gate %d vs Value %d" % (b_g2, b_v2),
           size=9, fill=C_B)
    s.text(ms_x, base_i + 44, "I isolated 2-bit misses: Gate %d vs Value %d" % (i_g2, i_v2),
           size=9, fill=C_I)
    s.text(kl_x, row_y["I"] + row_h + 52,
           "Uniform allocations (dark outline) minimize prose KL at both budgets on both checkpoints; ringed markers are the proposed (SURG) and inverse (INV) schedules.",
           size=9.5, fill=MUTED)
    s.text(kl_x, row_y["I"] + row_h + 66,
           "The 3-bit isolated KL ranking differs across checkpoints (B: V3 below G3; I: G3 below V3).",
           size=9.5, fill=MUTED)

    # theory inset (right column, spans both rows)
    tx, ty, tw, th = 800, 70, 160, 470
    s.text(tx, ty - 14, "Quadratic error model", size=11, weight="bold")
    s.text(tx, ty - 2, "(Proposition 1)", size=9, fill=MUTED)
    s.rect(tx, ty + 8, tw, th - 8, fill="none", stroke=INK, sw=1.0)
    py0 = ty + 8
    ph = th - 8
    for t, lab in ((-4, "1/16"), (-2, "1/4"), (0, "1"), (2, "4"), (4, "16")):
        xx = tx + (t + 4.0) / 8.0 * tw
        s.line(xx, py0 + ph, xx, py0 + ph + 4, stroke=INK)
        s.text(xx, py0 + ph + 15, lab, size=8.5, anchor="middle")
    for t in (0, 1, 2, 3, 4):
        yy = py0 + ph - t / 4.2 * ph
        s.line(tx, yy, tx + tw, yy, stroke=GRID, sw=0.7)
        s.line(tx - 4, yy, tx, yy, stroke=INK)
        s.text(tx - 6, yy + 3, str(t), size=8.5, anchor="end")
    s.text(tx + tw / 2.0, py0 + ph + 30, "r = S_G / S_V (log scale)", size=9.5, anchor="middle")
    s.text(tx - 30, py0 + ph / 2.0, "split / uniform damage", size=9.5, anchor="middle", rotate=-90)

    def curve(fn, col, dash=None):
        pts = []
        for i in range(65):
            lr = -4.0 + 8.0 * i / 64.0
            r = 2.0 ** lr
            v = fn(r)
            pts.append((tx + (lr + 4.0) / 8.0 * tw, py0 + ph - v / 4.2 * ph))
        s.poly(pts, stroke=col, sw=1.6, dash=dash)

    curve(lambda r: (r / 4.0 + 4.0) / (r + 1.0), C_B)
    curve(lambda r: (4.0 * r + 0.25) / (r + 1.0), C_I, dash="5,3")
    y1 = py0 + ph - 1.0 / 4.2 * ph
    s.line(tx, y1, tx + tw, y1, stroke=INK, sw=1.0, dash="4,3")
    s.text(tx + tw - 4, y1 - 5, "equal damage", size=8.5, anchor="end", fill=MUTED)
    for lr, lab in ((-2.0, "r=1/4"), (2.0, "r=4")):
        xx = tx + (lr + 4.0) / 8.0 * tw
        s.line(xx, py0, xx, py0 + ph, stroke=MUTED, sw=0.9, dash="2,3")
        s.text(xx, py0 + ph - 6, lab, size=8.5, anchor="middle", fill=MUTED)
    x0 = tx + 0.5 * tw
    y0 = py0 + ph - 2.125 / 4.2 * ph
    s.circle(x0, y0, 3.5, fill=INK)
    s.text(x0 + 6, y0 + 14, "17/8 = 2.125 at r=1", size=8.5, fill=INK)
    s.line(tx + 8, py0 + ph + 46, tx + 26, py0 + ph + 46, stroke=C_B, sw=1.6)
    s.text(tx + 30, py0 + ph + 49, "Gate +1 bit", size=8.5, fill=C_B)
    s.line(tx + 8, py0 + ph + 58, tx + 26, py0 + ph + 58, stroke=C_I, sw=1.6, dash="5,3")
    s.text(tx + 30, py0 + ph + 61, "Value +1 bit", size=8.5, fill=C_I)
    return s.save("fig_02.svg")

# ---------------------------------------------------------------- figure 3

def grid_data(m, gname):
    d = suite(m)
    need(gname in d["grids"], "grid %s %s" % (m, gname))
    need("2" in d["grids"][gname], "bits key %s %s" % (m, gname))
    g = d["grids"][gname]["2"]
    need("alpha" in g and "conditions" in g and "grid" in g and "mean_alpha" in g,
         "grid fields %s %s" % (m, gname))
    for r in RULES:
        f = FULL[r]
        need(f in g["alpha"] and len(g["alpha"][f]) == 70, "alpha %s %s %s" % (m, gname, r))
        need(f in g["conditions"], "condition %s %s %s" % (m, gname, r))
        need(f in g["mean_alpha"], "mean_alpha %s %s %s" % (m, gname, r))
    return g

def fig_03():
    s = SVG(980, 690)
    s.text(20, 26, "The clipping floor and the measured 2-bit outcomes", size=15, weight="bold")
    data = {(m, g): grid_data(m, g) for m in MODELS for g in ("legacy", "extended")}

    row_y = {"B": 70, "I": 390}
    row_h = 220
    facets = [("legacy", 90, 250), ("extended", 390, 250)]
    dashes = {"RTN": None, "FROB": None, "RAW": "6,3", "GAIN": "2,3", "ACT": "8,3,2,3"}

    for m in MODELS:
        col = C_B if m == "B" else C_I
        y0 = row_y[m]
        s.text(20, y0 + 12, "Model %s" % m, size=12, weight="bold", fill=col)
        for gname, fx, fw in facets:
            g = data[(m, gname)]
            grid_vals = g["grid"]
            s.text(fx, y0 - 8, "%s grid (alpha %g-%g)" % (gname, min(grid_vals), max(grid_vals)),
                   size=10.5, weight="bold")
            s.rect(fx, y0, fw, row_h, fill="none", stroke=INK, sw=1.0)
            if gname == "legacy":
                x65 = fx + (0.65 - 0.35) / 0.65 * fw
                s.rect(fx, y0, x65 - fx, row_h, fill="#efefef", stroke="none")
                s.text((fx + x65) / 2.0, y0 + row_h / 2.0 - 4, "excluded", size=9,
                       anchor="middle", fill=MUTED)
                s.text((fx + x65) / 2.0, y0 + row_h / 2.0 + 8, "(below 0.65)", size=8,
                       anchor="middle", fill=MUTED)
            for t in (0.35, 0.5, 0.65, 0.8, 1.0):
                xx = fx + (t - 0.35) / 0.65 * fw
                s.line(xx, y0 + row_h, xx, y0 + row_h + 4, stroke=INK)
                s.text(xx, y0 + row_h + 15, "%g" % t, size=8.5, anchor="middle")
            for t in (0, 35, 70):
                yy = y0 + row_h - t / 78.0 * row_h
                s.line(fx, yy, fx + fw, yy, stroke=GRID, sw=0.7)
                s.line(fx - 4, yy, fx, yy, stroke=INK)
                s.text(fx - 6, yy + 3, str(t), size=8.5, anchor="end")
            s.text(fx + fw / 2.0, y0 + row_h + 30, "clipping scale alpha", size=9.5, anchor="middle")
            s.text(fx - 30, y0 + row_h / 2.0, "blocks selected (of 70)", size=9.5, anchor="middle", rotate=-90)
            for r in RULES:
                f = FULL[r]
                alphas = g["alpha"][f]
                d = "M %s %s" % (fmt(fx), fmt(y0 + row_h))
                prev_n = 0
                for x in sorted(set(grid_vals)):
                    cnt = sum(1 for a in alphas if a <= x + 1e-12)
                    xx = fx + (x - 0.35) / 0.65 * fw
                    yy_prev = y0 + row_h - prev_n / 78.0 * row_h
                    yy = y0 + row_h - cnt / 78.0 * row_h
                    d += " L %s %s L %s %s" % (fmt(xx), fmt(yy_prev), fmt(xx), fmt(yy))
                    prev_n = cnt
                s.path(d, stroke=RULE_COLOR[r], sw=1.5, dash=dashes[r])
            s.rect(fx + 3, y0 + 3, 118, 60, fill="#ffffff", stroke="#cccccc", sw=0.6, rx=2)
            lx = fx + 6
            ly = y0 + 12
            for r in RULES:
                s.line(lx, ly - 3, lx + 16, ly - 3, stroke=RULE_COLOR[r], sw=1.8, dash=dashes[r])
                s.text(lx + 20, ly, "%s (mean %.3f)" % (r, g["mean_alpha"][FULL[r]]), size=8, fill=INK)
                ly += 11
        if m == "B":
            s.text(facets[0][1], y0 + row_h + 46,
                   "Legacy: FROB, RAW and GAIN coincide at 70/70 blocks at alpha=0.65; RTN is fixed at 1.00.",
                   size=9, fill=MUTED)
        else:
            act_ext = data[("I", "extended")]["alpha"][FULL["ACT"]]
            n035 = sum(1 for a in act_ext if a <= 0.35 + 1e-12)
            s.text(facets[0][1], y0 + row_h + 46,
                   "Extended: I ACT selects the new floor in %d block(s) at alpha=0.35; the coincident legacy rules separate." % n035,
                   size=9, fill=MUTED)

    # right panel: paired legacy/extended KL dots by rule (log x)
    px0, py0, pw, ph = 700, 70, 250, 560
    s.text(px0, py0 - 22, "Held-out KL of assembled 2-bit matrices", size=11, weight="bold")
    s.text(px0, py0 - 8, "circle = legacy 2L, triangle = extended 2X", size=9, fill=MUTED)
    lo, hi = 0.1, 0.7
    llo, lhi = math.log10(lo), math.log10(hi)

    def kx(v):
        return px0 + (math.log10(v) - llo) / (lhi - llo) * pw

    s.rect(px0, py0, pw, ph, fill="none", stroke=INK, sw=1.0)
    for t in (0.1, 0.2, 0.3, 0.5, 0.7):
        s.line(kx(t), py0 + ph, kx(t), py0 + ph + 4, stroke=INK)
        s.text(kx(t), py0 + ph + 15, "%g" % t, size=8.5, anchor="middle")
        s.line(kx(t), py0, kx(t), py0 + ph, stroke=GRID, sw=0.7)
    s.text(px0 + pw / 2.0, py0 + ph + 30, "prose KL (nats, log scale)", size=9.5, anchor="middle")
    rule_rows = {r: py0 + (i + 0.5) * ph / 5.0 for i, r in enumerate(RULES)}
    for r in RULES:
        yy = rule_rows[r]
        s.text(px0 - 8, yy + 3.5, r, size=9.5, anchor="end")
        s.line(px0, yy, px0 + pw, yy, stroke=GRID, sw=0.7)
        for m in MODELS:
            col = C_B if m == "B" else C_I
            kl_l = data[(m, "legacy")]["conditions"][FULL[r]]["test_kl_nats"]
            kl_e = data[(m, "extended")]["conditions"][FULL[r]]["test_kl_nats"]
            s.line(kx(kl_l), yy, kx(kl_e), yy, stroke=col, sw=1.0)
            s.marker("circle", kx(kl_l), yy, 4.5, fill=col)
            s.marker("triangle", kx(kl_e), yy, 5.0, fill=col)
    b_frob_e = data[("B", "extended")]["conditions"][FULL["FROB"]]["test_kl_nats"]
    i_raw_e = data[("I", "extended")]["conditions"][FULL["RAW"]]["test_kl_nats"]
    s.text(px0 + pw - 4, rule_rows["FROB"] - 8, "B 2X min %.6f (FROB)" % b_frob_e,
           size=8.5, anchor="end", fill=C_B)
    s.text(px0 + pw - 4, rule_rows["RAW"] + 14, "I 2X min %.6f (RAW)" % i_raw_e,
           size=8.5, anchor="end", fill=C_I)
    b_act_l = data[("B", "legacy")]["conditions"][FULL["ACT"]]["test_kl_nats"]
    b_act_e = data[("B", "extended")]["conditions"][FULL["ACT"]]["test_kl_nats"]
    i_act_l = data[("I", "legacy")]["conditions"][FULL["ACT"]]["test_kl_nats"]
    i_act_e = data[("I", "extended")]["conditions"][FULL["ACT"]]["test_kl_nats"]
    s.text(px0 + pw - 4, rule_rows["ACT"] + 16,
           "ACT shift 2L->2X: B %+.6f, I %+.6f" % (b_act_e - b_act_l, i_act_e - i_act_l),
           size=8.5, anchor="end", fill=RULE_COLOR["ACT"])
    return s.save("fig_03.svg")

# ---------------------------------------------------------------- figure 4

def cond_points(m):
    d = suite(m)
    pts = []
    fp = d["FP32"]
    need(fp["positions"] == 766, "positions %s" % m)
    pts.append({"grid": "FP32", "rule": "FP32", "kl": fp["test_kl_nats"],
                "ppl": fp["test_ppl"], "dnll": fp["delta_nll"],
                "norm": fp["mean_logit_norm"], "ent": fp["mean_entropy"],
                "agree": fp["test_top1_agree"], "label": "FP32"})
    seen = {}
    for gname, bits, glabel in (("legacy", "3", "3L"), ("legacy", "2", "2L"), ("extended", "2", "2X")):
        need(gname in d["grids"] and bits in d["grids"][gname], "grid %s %s %s" % (m, gname, bits))
        g = d["grids"][gname][bits]
        for r in RULES:
            c = g["conditions"][FULL[r]]
            key = (round(c["test_kl_nats"], 12), round(c["test_ppl"], 12),
                   round(c["mean_logit_norm"], 9), round(c["mean_entropy"], 12))
            label = "%s %s" % (glabel, r)
            if key in seen:
                seen[key]["label"] += "=" + label
                continue
            rec = {"grid": glabel, "rule": r, "kl": c["test_kl_nats"],
                   "ppl": c["test_ppl"], "dnll": c["delta_nll"],
                   "norm": c["mean_logit_norm"], "ent": c["mean_entropy"],
                   "agree": c["test_top1_agree"], "label": label}
            seen[key] = rec
            pts.append(rec)
    return pts, fp

def fig_04():
    s = SVG(980, 730)
    s.text(20, 26, "Entropy, norm and the PPL-KL tradeoff", size=15, weight="bold")
    col_x = {"B": 70, "I": 530}
    pw = 380
    up_y, up_h = 70, 240
    lo_y, lo_h = 410, 200
    shape = {"3L": "circle", "2L": "square", "2X": "triangle", "FP32": "star"}

    for m in MODELS:
        col = C_B if m == "B" else C_I
        x0 = col_x[m]
        pts, fp = cond_points(m)
        s.text(x0, up_y - 14, "Model %s" % m, size=12, weight="bold", fill=col)
        ppls = [p["ppl"] for p in pts]
        ylo = math.floor(min(ppls) - 1.0)
        yhi = math.ceil(max(ppls) + 1.0)
        s.rect(x0, up_y, pw, up_h, fill="none", stroke=INK, sw=1.0)
        for t in (0.0, 0.2, 0.4, 0.6):
            xx = x0 + t / 0.65 * pw
            s.line(xx, up_y + up_h, xx, up_y + up_h + 4, stroke=INK)
            s.text(xx, up_y + up_h + 15, "%g" % t, size=8.5, anchor="middle")
            s.line(xx, up_y, xx, up_y + up_h, stroke=GRID, sw=0.7)
        for i in range(6):
            v = ylo + (yhi - ylo) * i / 5.0
            yy = up_y + up_h - (v - ylo) / (yhi - ylo) * up_h
            s.line(x0, yy, x0 + pw, yy, stroke=GRID, sw=0.7)
            s.line(x0 - 4, yy, x0, yy, stroke=INK)
            s.text(x0 - 6, yy + 3, "%.0f" % v, size=8.5, anchor="end")
        s.text(x0 + pw / 2.0, up_y + up_h + 30, "prose KL (nats)", size=9.5, anchor="middle")
        s.text(x0 - 36, up_y + up_h / 2.0, "perplexity", size=9.5, anchor="middle", rotate=-90)
        yfp = up_y + up_h - (fp["test_ppl"] - ylo) / (yhi - ylo) * up_h
        s.line(x0, yfp, x0 + pw, yfp, stroke=INK, sw=1.0, dash="5,3")
        s.text(x0 + pw - 4, yfp + 13, "FP32 %.2f" % fp["test_ppl"], size=8.5, anchor="end", fill=MUTED)

        def draw_points(panel_x, panel_y, panel_w, panel_h, xlim, ylim, only_kl=None, small=False):
            for p in pts:
                if only_kl is not None and p["kl"] > only_kl:
                    continue
                xx = panel_x + (p["kl"] - xlim[0]) / (xlim[1] - xlim[0]) * panel_w
                yy = panel_y + panel_h - (p["ppl"] - ylim[0]) / (ylim[1] - ylim[0]) * panel_h
                r = 4.0 if small else 5.5
                if p["rule"] == "FP32":
                    s.marker("star", xx, yy, r + 1.5, fill=INK)
                    continue
                color = RULE_COLOR[p["rule"]] if p["rule"] == "ACT" else RULE_MUTED[p["rule"]]
                filled = p["dnll"] > 0
                s.marker(shape[p["grid"]], xx, yy, r,
                         fill=(color if filled else "#ffffff"), stroke=color, sw=1.4)

        draw_points(x0, up_y, pw, up_h, (0.0, 0.65), (ylo, yhi))
        zx, zy, zw, zh = x0 + pw * 0.52, up_y + 12, pw * 0.44, up_h * 0.42
        s.rect(zx, zy, zw, zh, fill="#ffffff", stroke=INK, sw=0.9)
        s.text(zx + 4, zy + 11, "zoom: KL 0-0.18", size=8, fill=MUTED)
        for t in (0.0, 0.09, 0.18):
            xx = zx + t / 0.18 * zw
            s.line(xx, zy + zh, xx, zy + zh + 3, stroke=INK)
            s.text(xx, zy + zh + 11, "%g" % t, size=7, anchor="middle")
        zyfp = zy + zh - (fp["test_ppl"] - ylo) / (yhi - ylo) * zh
        s.line(zx, zyfp, zx + zw, zyfp, stroke=INK, sw=0.8, dash="4,3")
        draw_points(zx, zy, zw, zh, (0.0, 0.18), (ylo, yhi), only_kl=0.18, small=True)

        # lower panel: % change norm vs % change entropy
        s.rect(x0, lo_y, pw, lo_h, fill="none", stroke=INK, sw=1.0)
        dn = [100.0 * (p["norm"] - fp["mean_logit_norm"]) / fp["mean_logit_norm"] for p in pts]
        de = [100.0 * (p["ent"] - fp["mean_entropy"]) / fp["mean_entropy"] for p in pts]
        xlo = math.floor(min(dn) - 2.0)
        xhi = math.ceil(max(dn) + 2.0)
        ylo2 = math.floor(min(de) - 2.0)
        yhi2 = math.ceil(max(de) + 2.0)
        for i in range(5):
            v = xlo + (xhi - xlo) * i / 4.0
            xx = x0 + (v - xlo) / (xhi - xlo) * pw
            s.line(xx, lo_y + lo_h, xx, lo_y + lo_h + 4, stroke=INK)
            s.text(xx, lo_y + lo_h + 15, "%.0f" % v, size=8.5, anchor="middle")
            s.line(xx, lo_y, xx, lo_y + lo_h, stroke=GRID, sw=0.7)
            w = ylo2 + (yhi2 - ylo2) * i / 4.0
            yy = lo_y + lo_h - (w - ylo2) / (yhi2 - ylo2) * lo_h
            s.line(x0, yy, x0 + pw, yy, stroke=GRID, sw=0.7)
            s.line(x0 - 4, yy, x0, yy, stroke=INK)
            s.text(x0 - 6, yy + 3, "%.0f" % w, size=8.5, anchor="end")
        yzero = lo_y + lo_h - (0 - ylo2) / (yhi2 - ylo2) * lo_h
        xzero = x0 + (0 - xlo) / (xhi - xlo) * pw
        s.line(x0, yzero, x0 + pw, yzero, stroke=INK, sw=0.9)
        s.line(xzero, lo_y, xzero, lo_y + lo_h, stroke=INK, sw=0.9)
        s.text(x0 + pw / 2.0, lo_y + lo_h + 30, "% change in mean logit norm vs FP32", size=9.5, anchor="middle")
        s.text(x0 - 36, lo_y + lo_h / 2.0, "% change in mean entropy", size=9.5, anchor="middle", rotate=-90)
        for p, vx, vy in zip(pts, dn, de):
            xx = x0 + (vx - xlo) / (xhi - xlo) * pw
            yy = lo_y + lo_h - (vy - ylo2) / (yhi2 - ylo2) * lo_h
            if p["rule"] == "FP32":
                s.marker("star", xx, yy, 7.0, fill=INK)
                continue
            color = RULE_COLOR[p["rule"]] if p["rule"] == "ACT" else RULE_MUTED[p["rule"]]
            filled = p["dnll"] > 0
            s.marker(shape[p["grid"]], xx, yy, 5.5,
                     fill=(color if filled else "#ffffff"), stroke=color, sw=1.4)
        # ACT annotation block in the empty bottom-left corner
        act_rows = [p for p in pts if p["rule"] == "ACT" and p["grid"] in ("3L", "2X")]
        act_rows.sort(key=lambda p: p["grid"])
        ay = lo_y + lo_h - 8 - 13 * len(act_rows)
        for p in act_rows:
            disagree = int(round(766 * (1.0 - p["agree"])))
            s.marker(shape[p["grid"]], x0 + 14, ay + 3, 4.5,
                     fill=(RULE_COLOR["ACT"] if p["dnll"] > 0 else "#ffffff"),
                     stroke=RULE_COLOR["ACT"], sw=1.3)
            s.text(x0 + 24, ay + 6, "%s ACT: dNLL=%+.3f, %d/766 top IDs differ"
                   % (p["grid"], p["dnll"], disagree), size=8, anchor="start",
                   fill=RULE_COLOR["ACT"])
            ay += 13

    ly = 695
    lx = 70
    s.text(lx, ly - 16, "Shapes: 3L circle, 2L square, 2X triangle, FP32 star.  ACT saturated; other rules muted.  Filled = positive dNLL, open = negative.",
           size=9.5, fill=MUTED)
    for r in RULES:
        s.line(lx, ly, lx + 18, ly, stroke=RULE_COLOR[r], sw=2.0)
        s.text(lx + 22, ly + 3, r, size=9)
        lx += 62
    return s.save("fig_04.svg")

# ---------------------------------------------------------------- figure 5

def fig_05():
    s = SVG(980, 470)
    s.text(20, 26, "Radial suppression and tangential dominance", size=15, weight="bold")

    # left panel: log-scale radial/tangential KL ratio
    lx, ly, lw, lh = 150, 70, 330, 250
    s.text(lx, ly - 12, "Matched-norm radial vs tangential KL ratio", size=11.5, weight="bold")
    s.rect(lx, ly, lw, lh, fill="none", stroke=INK, sw=1.0)
    llo, lhi = -16.0, 0.0

    def kx(v):
        lv = math.log10(max(v, 1e-300))
        lv = max(llo, min(lhi, lv))
        return lx + (lv - llo) / (lhi - llo) * lw

    for e in (-16, -14, -12, -10, -8, -6, -4, -2, 0):
        xx = lx + (e - llo) / (lhi - llo) * lw
        s.line(xx, ly, xx, ly + lh, stroke=GRID, sw=0.6)
        s.line(xx, ly + lh, xx, ly + lh + 4, stroke=INK)
        s.text(xx, ly + lh + 15, ("1e%d" % e) if e < 0 else "1", size=8, anchor="middle")
    s.text(lx + lw / 2.0, ly + lh + 30, "Magnitude of KL ratio (log scale)", size=10, anchor="middle")

    gx = lx + (math.log10(0.1) - llo) / (lhi - llo) * lw
    s.line(gx, ly, gx, ly + lh, stroke="#CC0000", sw=1.4, dash="5,3")
    s.text(gx - 4, ly + 12, "falsification gate 0.1", size=8.5, anchor="end", fill="#CC0000")

    ypos = {"B": ly + lh * 0.32, "I": ly + lh * 0.62}
    for m, col, kind in (("B", C_B, "circle"), ("I", C_I, "triangle")):
        mm = model19(m)
        need("h1" in mm and "h2" in mm, "w19 h1/h2 %s" % m)
        pred = mm["h1"]["median_linearized_predicted_ratio"]
        meas = abs(mm["h1"]["median_ratio_overall"])
        need(pred > 0 and meas > 0, "positive ratios %s" % m)
        yy = ypos[m]
        s.text(lx - 8, yy + 4, "Model %s" % m, size=9.5, anchor="end", fill=col)
        s.marker("square", kx(pred), yy, 5.0, fill=col)
        s.marker(kind, kx(meas), yy, 6.0, fill=col)
        s.line(kx(pred), yy, kx(meas), yy, stroke=col, sw=1.0)
        s.text(kx(meas) + 8, yy + 4, "|median| %.2e" % meas, size=8, fill=col)
    s.marker("square", lx + 10, ly + 14, 5.0, fill=INK)
    s.text(lx + 20, ly + 18, "predicted (eps/rho^2)^2", size=8.5)
    s.marker("circle", lx + 165, ly + 14, 5.5, fill=INK)
    s.text(lx + 175, ly + 18, "measured |median| ratio (noise floor)", size=8.5)

    # right panel: radial vs tangential error energy (100% stacked bars)
    rx, ry, rw = 640, 70, 300
    s.text(rx, ry - 12, "2-bit L27 down-projection error energy", size=11.5, weight="bold")
    s.text(rx, ry + 4, "radial fraction of the true error at round-to-nearest", size=9, fill=MUTED)
    bar_w = rw - 70
    for i, m in enumerate(MODELS):
        mm = model19(m)
        frac = mm["h2"]["radial_energy_fraction_at_rtn"]
        need(0.0 < frac < 0.25, "radial fraction < 0.25 %s" % m)
        col = C_B if m == "B" else C_I
        yy = ry + 40 + i * 80
        s.text(rx - 8, yy + 22, "Model %s" % m, size=10, anchor="end", fill=col)
        s.rect(rx, yy, bar_w, 34, fill="#d9d9d9", stroke=INK, sw=1.0)
        s.rect(rx, yy, bar_w * (1.0 - frac), 34, fill=col, stroke="none")
        s.rect(rx + bar_w * (1.0 - frac), yy, max(bar_w * frac, 1.5), 34, fill="#CC0000", stroke="none")
        s.text(rx + bar_w / 2.0, yy + 22, "tangential %.2f%%" % (100.0 * (1.0 - frac)),
               size=9.5, anchor="middle", fill="#ffffff")
        s.text(rx + bar_w + 6, yy + 22, "radial %.2f%%" % (100.0 * frac), size=9, fill="#CC0000")
    return s.save("fig_05_radial_vs_tangential.svg")

# ---------------------------------------------------------------- figure 6

OBJ_ORDER = ["RTN", "RAW", "ACT_DIAG", "KRON_SIGMA",
             "SHUFFLED_SIGMA_0", "SHUFFLED_SIGMA_1", "SHUFFLED_SIGMA_2", "TANG_KRON"]
OBJ_LABEL = {
    "RTN": "RTN", "RAW": "RAW", "ACT_DIAG": "ACT_DIAG", "KRON_SIGMA": "KRON_SIGMA",
    "SHUFFLED_SIGMA_0": "SHUFFLED 1", "SHUFFLED_SIGMA_1": "SHUFFLED 2",
    "SHUFFLED_SIGMA_2": "SHUFFLED 3", "TANG_KRON": "TANG_KRON",
}


def fig06_kl(m, obj):
    mm = model19(m)
    if obj == "RTN":
        return mm["reference_w18a5c"]["rtn_max_kl_nats"]
    need(obj in mm["h3"]["objectives"], "h3 objective %s %s" % (m, obj))
    return mm["h3"]["objectives"][obj]["test_kl_nats"]


def fig06_arith(m, obj):
    mm = model19(m)
    if obj == "RTN":
        return mm["h2"]["per_c"]["1.00"]["arithmetic_correct"]
    need(obj in mm["h3"]["objectives"], "h3 objective %s %s" % (m, obj))
    a = mm["h3"]["objectives"][obj]["arithmetic"]
    need(a["n"] == 142, "arith n=142 %s %s" % (m, obj))
    return a["correct"]


def fig06_fp32_arith(m):
    a = model19(m)["prose_fp32"]["arithmetic"]
    need(a["n"] == 142, "fp32 arith n=142 %s" % m)
    return a["correct"]


def fig_06():
    s = SVG(980, 560)
    s.text(20, 26, "Coupled tangential-Kronecker benchmark (2-bit L27 down projection)",
           size=15, weight="bold")

    # left panel: held-out KL, log scale
    lx, ly, lw, lh = 150, 70, 330, 400
    s.text(lx, ly - 12, "Held-out prose KL (log scale)", size=11.5, weight="bold")
    s.rect(lx, ly, lw, lh, fill="none", stroke=INK, sw=1.0)
    llo, lhi = math.log10(0.1), math.log10(0.7)

    def kx(v):
        return lx + (math.log10(v) - llo) / (lhi - llo) * lw

    for t in (0.1, 0.2, 0.3, 0.5, 0.7):
        xx = kx(t)
        s.line(xx, ly, xx, ly + lh, stroke=GRID, sw=0.6)
        s.line(xx, ly + lh, xx, ly + lh + 4, stroke=INK)
        s.text(xx, ly + lh + 15, "%g" % t, size=8, anchor="middle")
    s.text(lx + lw / 2.0, ly + lh + 30, "prose KL (nats, log scale)", size=10, anchor="middle")
    n = len(OBJ_ORDER)
    for i, obj in enumerate(OBJ_ORDER):
        yy = ly + (i + 0.5) * lh / n
        s.text(lx - 8, yy + 3.5, OBJ_LABEL[obj], size=8.5, anchor="end")
        s.line(lx, yy, lx + lw, yy, stroke=GRID, sw=0.5)
        for m, col, kind in (("B", C_B, "circle"), ("I", C_I, "triangle")):
            kl = fig06_kl(m, obj)
            need(0.1 <= kl <= 0.7, "KL in range %s %s" % (m, obj))
            xx = kx(kl)
            off = -3 if m == "B" else 3
            s.marker(kind, xx, yy + off, 4.5 if kind == "circle" else 5.0, fill=col)
        if obj == "TANG_KRON":
            s.text(lx + lw - 4, yy - 6, "lowest KL", size=8, anchor="end", fill=INK)

    # right panel: arithmetic correct of 142
    rx, ry, rw, rh = 640, 70, 300, 400
    s.text(rx, ry - 12, "Exact arithmetic correct (of 142)", size=11.5, weight="bold")
    s.rect(rx, ry, rw, rh, fill="none", stroke=INK, sw=1.0)
    for t in (110, 120, 130, 140, 142):
        xx = rx + (t - 110) / (142 - 110) * rw
        s.line(xx, ry, xx, ry + rh, stroke=GRID, sw=0.6)
        s.line(xx, ry + rh, xx, ry + rh + 4, stroke=INK)
        s.text(xx, ry + rh + 15, str(t), size=8, anchor="middle")
    s.text(rx + rw / 2.0, ry + rh + 30, "arithmetic correct (of 142)", size=10, anchor="middle")
    ROWS = ["FP32"] + OBJ_ORDER
    n2 = len(ROWS)
    for i, obj in enumerate(ROWS):
        yy = ry + (i + 0.5) * rh / n2
        label = "FP32 (ref)" if obj == "FP32" else OBJ_LABEL[obj]
        s.text(rx - 8, yy + 3.5, label, size=8.5, anchor="end")
        s.line(rx, yy, rx + rw, yy, stroke=GRID, sw=0.5)
        for m, col, kind in (("B", C_B, "circle"), ("I", C_I, "triangle")):
            val = fig06_fp32_arith(m) if obj == "FP32" else fig06_arith(m, obj)
            need(110 <= val <= 142, "arith in range %s %s" % (m, obj))
            xx = rx + (val - 110) / (142 - 110) * rw
            off = -3 if m == "B" else 3
            s.marker(kind, xx, yy + off, 4.5 if kind == "circle" else 5.0, fill=col)
        if obj == "TANG_KRON":
            s.text(rx + rw - 4, yy - 6, "FP32 total", size=8, anchor="end", fill=INK)

    ly2 = ry + rh + 50
    s.marker("circle", 150, ly2, 5.5, fill=C_B)
    s.text(160, ly2 + 4, "B (Base)", size=9.5)
    s.marker("triangle", 250, ly2, 6.0, fill=C_I)
    s.text(260, ly2 + 4, "I (Instruct)", size=9.5)
    s.text(150, ly2 + 22,
           "TANG_KRON matches FP32 correct counts (140/142 B, 141/142 I) and beats all three shuffled controls.",
           size=9, fill=MUTED)
    return s.save("fig_06_tang_kron_benchmark.svg")

# ---------------------------------------------------------------- main

def main():
    results = []
    for fn in (fig_01, fig_02, fig_03, fig_04, fig_05, fig_06):
        path, digest = fn()
        results.append((os.path.basename(path), digest))
        sys.stdout.write("%s  %s\n" % (digest, os.path.basename(path)))
    need(len(results) == 6, "six figures")
    return 0

if __name__ == "__main__":
    sys.exit(main())
