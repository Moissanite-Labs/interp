#!/usr/bin/env python3
"""Deterministic vector figures for the diffusion scan-cycle paper.

Pure Python stdlib. Emits four publication-grade SVG figures into ./figures/.
No matplotlib, no network, no randomness, no timestamps: byte-identical output
across runs and interpreter modes. Every check raises SystemExit with a
message (no bare asserts anywhere).

Exact examples, cost assumptions and measured results are labelled separately.
"""

import os

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "figures")

FONT = "'Liberation Sans',Arial,'DejaVu Sans',sans-serif"
INK = "#152e42"
MUTED = "#425867"
GRID = "#d9d9d9"
BLUE = "#0072B2"
VERM = "#b04412"
GREEN = "#00775f"
GOLD = "#E69F00"
GREY = "#546977"
LIGHT = "#edf3f6"


def need(cond, msg):
    if not cond:
        raise SystemExit("figure check failed: %s" % msg)


def esc(s):
    return (str(s).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;"))


class SVG:
    def __init__(self, w, h):
        self.w = w
        self.h = h
        self.el = []

    def add(self, s):
        self.el.append(s)

    def rect(self, x, y, w, h, fill="none", stroke=INK, sw=1.0, rx=0, dash=None):
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        r = ' rx="%d"' % rx if rx else ""
        self.add('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="%s" '
                 'stroke="%s" stroke-width="%.1f"%s%s/>' % (x, y, w, h, fill, stroke, sw, r, d))

    def line(self, x1, y1, x2, y2, stroke=INK, sw=1.0, dash=None):
        d = ' stroke-dasharray="%s"' % dash if dash else ""
        self.add('<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s" '
                 'stroke-width="%.1f"%s/>' % (x1, y1, x2, y2, stroke, sw, d))

    def text(self, x, y, s, size=16, fill=INK, anchor="middle", weight="normal", style="normal"):
        self.add('<text x="%.1f" y="%.1f" font-family="%s" font-size="%.1f" fill="%s" '
                 'text-anchor="%s" font-weight="%s" font-style="%s">%s</text>'
                 % (x, y, FONT, size, fill, anchor, weight, style, esc(s)))

    def arrow(self, x1, y1, x2, y2, stroke=INK, sw=1.4):
        self.line(x1, y1, x2, y2, stroke, sw)
        import math
        ang = math.atan2(y2 - y1, x2 - x1)
        L = 7.0
        for da in (2.6, -2.6):
            self.line(x2, y2,
                      x2 + L * math.cos(ang + da), y2 + L * math.sin(ang + da),
                      stroke, sw)

    def save(self, name):
        need(self.el, "empty figure %s" % name)
        body = "\n".join(self.el)
        doc = ('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" '
               'viewBox="0 0 %d %d">\n%s\n</svg>\n' % (self.w, self.h, self.w, self.h, body))
        path = os.path.join(OUT, name)
        with open(path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(doc)
        return path


# ---------------------------------------------------------------- figure 1

def fig_01():
    s = SVG(940, 530)
    s.text(470, 30, "The synchronous scan cycle and the ordering audit", size=20, weight="bold")
    s.text(470, 54, "One diffusion step is one transaction on an immutable snapshot", size=15, fill=MUTED)

    stages = [
        ("1. Read-All", "freeze input, validate tags"),
        ("2. Compute", "scores, target or velocity"),
        ("3. Relaminarise", "task-specific filters"),
        ("4. Project", "joint constraints if required"),
        ("5. Latch / Reset", "hysteresis, dwell, priority"),
        ("6. Commit-All", "verify, barrier, publish epoch"),
    ]
    bw, bh = 250, 64
    xs = [40, 345, 650]
    ys = [80, 190]
    pos = []
    for i, (name, sub) in enumerate(stages):
        row = i // 3
        col = i % 3
        x = xs[col]
        y = ys[row]
        if row == 1:
            x = xs[2 - col]
        pos.append((x, y))
        s.rect(x, y, bw, bh, fill=LIGHT, stroke=INK, sw=1.2, rx=8)
        s.text(x + bw / 2, y + 26, name, size=16, weight="bold")
        s.text(x + bw / 2, y + 45, sub, size=13, fill=MUTED)
    # arrows: top row left to right, down, bottom row right to left, return
    for i in range(2):
        x1, y1 = pos[i]
        x2, y2 = pos[i + 1]
        s.arrow(x1 + bw, y1 + bh / 2, x2, y2 + bh / 2)
    x1, y1 = pos[2]
    x2, y2 = pos[3]
    s.arrow(x1 + bw / 2, y1 + bh, x2 + bw / 2, y2)
    for i in range(3, 5):
        x1, y1 = pos[i]
        x2, y2 = pos[i + 1]
        s.arrow(x1, y1 + bh / 2, x2 + bw, y2 + bh / 2)
    # return arrow from commit-all back to read-all, routed around the left side
    x1, y1 = pos[5]
    s.line(x1, y1 + bh / 2, 18, y1 + bh / 2, MUTED, 1.2, dash="4 3")
    s.line(18, y1 + bh / 2, 18, pos[0][1] + bh / 2, MUTED, 1.2, dash="4 3")
    s.arrow(18, pos[0][1] + bh / 2, pos[0][0] - 2, pos[0][1] + bh / 2, MUTED, 1.2)
    s.text(24, 172, "next tick", size=13, fill=MUTED, anchor="start")

    # training / inference boundary
    by = 320
    s.rect(40, by, 420, 56, fill="#e8f2ec", stroke=GREEN, sw=1.2, rx=6)
    s.text(250, by + 24, "Train smooth proposals", size=16, weight="bold", fill=GREEN)
    s.text(250, by + 42, "cross-entropy or velocity regression, no hard state", size=13, fill=MUTED)
    s.rect(480, by, 420, 56, fill="#fbeee6", stroke=VERM, sw=1.2, rx=6)
    s.text(690, by + 24, "Apply hard latches at inference", size=16, weight="bold", fill=VERM)
    s.text(690, by + 42, "hysteresis, interlocks, projections on frozen weights", size=13, fill=MUTED)
    s.line(470, by - 8, 470, by + 64, INK, 1.6, dash="5 3")
    s.text(470, by - 14, "frozen weights", size=13, fill=MUTED)

    # ordering audit bars
    ay = 420
    s.text(40, ay, "Pairwise order tests on 30 operations", size=16,
           weight="bold", anchor="start")
    stacked(s,40,440,860,36,[(210,VERM,"210 unequal"),(225,BLUE,"225 finite agreements")])
    s.text(470,507,"435 pairs tested on up to 96 records each. Agreement on these inputs does not prove commutation.",15,MUTED)
    return s.save("fig_01_dssc_scan_cycle.svg")


def stacked(s,x,y,width,h,parts):
    total=sum(n for n,_,_ in parts)
    for n,colour,label in parts:
        w=width*n/total
        s.rect(x,y,w,h,colour,"none")
        s.text(x+w/2,y+h/2+5,label,15,"white",weight="bold")
        x+=w


def frame(title,subtitle,h=500):
    s=SVG(940,h)
    s.text(470,26,title,21,weight="bold")
    s.text(470,51,subtitle,15,MUTED)
    s.line(15,69,925,69,INK,2)
    return s


def label(s,x,y,txt,colour=INK):
    s.text(x,y,txt,17,colour,"start","bold")


def note(s,x,y,txt):
    s.text(x,y,txt,15,MUTED,"start")


def matrix(s,x,y,widths,rows,colours=None,pitch=31):
    for j in range(1,len(widths)):
        divider=x+sum(widths[:j])
        s.line(divider,y-20,divider,y-20+pitch*len(rows),GRID)
    for i,row in enumerate(rows):
        need(len(row)==len(widths),"matrix columns")
        if i%2==0:
            s.rect(x,y-20,sum(widths),pitch,LIGHT,"none")
        left=x
        for j,(width,value) in enumerate(zip(widths,row)):
            right=j!=0
            fill=colours[j] if colours and i else INK
            if i and j and value.endswith("x") and rows[0][0]=="Suite":
                # Identical linear scale across the three measured speedup columns.
                s.rect(left+11,y-10,134,9,"#dde6eb","none")
                s.rect(left+11,y-10,134*float(value[:-1])/800,9,fill,"none")
            s.text(left+(width-9 if right else 9),y,value,15,fill,
                   "end" if right else "start","normal" if i else "bold")
            left+=width
        y+=pitch


def fig_02():
    s=frame("Four ways to control a proposed update","Exact examples   /   Each panel reports its own quantity and assumptions",490)
    s.line(470,82,470,479,GRID)
    s.line(15,274,925,274,GRID)
    label(s,22,101,"A   Transient growth")
    matrix(s,22,136,[163,74,96,96],[
        ["Euler step","Size","Energy","Radius"],
        ["Raw","1/2","13/2","1/2"],
        ["Symmetric","1/2","29/16","7/4"],
        ["Shifted","1/4","29/64","7/8"]])
    note(s,22,257,"Energy starts at 1 on the second axis.")
    label(s,490,101,"B   Spectral gains at ν = 1/2")
    matrix(s,490,136,[75,75,75,75,68,67],[
        ["Mode","1","2","3","4","Ratio"],
        ["p = 1","2/3","1/3","2/11","1/9","6x"],
        ["p = 2","2/3","1/9","2/83","1/129","86x"]])
    note(s,490,231,"Ratio compares mode 1 with mode 4.")
    note(s,490,257,"At ν = 1, mode 1 retains half its amplitude.")
    label(s,22,309,"C   Flux at fixed divergence")
    note(s,22,338,"3 × 3 grid with 12 oriented edges")
    for i,(name,value) in enumerate([("Initial action",126),("Gradient",122)]):
        y=360+i*43
        note(s,22,y+16,name)
        s.rect(154,y,244,23,BLUE,"none")
        if i==0:
            s.rect(398,y,8,23,VERM,"none")
        s.text(448,y+17,value,16,INK,"end","bold")
    note(s,22,464,"The cycle accounts for 4 units of action.")
    label(s,490,309,"D   Axial and transverse amplitudes")
    matrix(s,490,352,[220,90,125],[
        ["Operator","Axial","Transverse"],
        ["Scaled RMSNorm","0","1"],
        ["Honeycomb, β = 3/4","1","1/4"]])
    note(s,490,444,"RMSNorm uses zero regularisation before gains.")
    note(s,490,469,"Honeycomb keeps a fixed reference axis.")
    return s.save("fig_02_relaminarization_4ops.svg")


def fig_03():
    s=frame("Memory costs and CPU speedups","The upper panels use assumed costs. The lower panel reports timings on one shared CPU.",526)
    label(s,20,103,"A   Cost per transfer")
    matrix(s,20,140,[120,85,85,130],[["Register","L1","L2","HBM"],["1","5","20","640"]])
    note(s,20,214,"Direct L1 to HBM spill costs 640/5 = 128x")
    note(s,20,236,"per extra element in this model.")
    label(s,488,103,"B   Codec costs cross at K* = 3/2")
    matrix(s,488,140,[160,80,95,90],[["Cost","K = 1","K = 1.5","K = 2"],
        ["Internal","500","750","1,000"],["External","700","750","800"]])
    note(s,488,236,"Internal 500K, external 600 + 100K.")
    s.line(470,87,470,247,GRID)
    s.line(15,267,925,267,GRID)
    label(s,20,304,"C   Stage 1 measured speedup over scalar Python")
    matrix(s,20,345,[135,240,254,266],[
        ["Suite","Original, 1 thread","Original, 8 threads","Repository, 8 threads"],
        ["A","180.77x","676.12x","709.35x"],
        ["B1","118.64x","757.31x","779.61x"],
        ["B2","94.22x","447.45x","481.24x"]], [INK,GREY,BLUE,GREEN])
    note(s,20,479,"Bars run from 0 to 800x. Suite A skipped 89.58% of proposals with identical decisions.")
    note(s,20,504,"Hot arrays total 13,960 B, 32 B and 22,104 B per case respectively. Cache residency was unmeasured.")
    return s.save("fig_03_silicon_mirror_cliff.svg")


def fig_04():
    s=frame("Stage 2    /    6/7 PASS across five seeds","N1 passed 3/4 gates. N2 passed 3/3. The first Stage 2 run took 12.13 s including training and evaluation.",565)
    s.line(470,84,470,548,GRID)
    s.line(15,320,925,320,GRID)
    label(s,20,104,"A   N1 failed rows (scale 0 to 100%)")
    for i,(name,count,col) in enumerate([("Irreversible",9626,GREY),("Unhysteretic",9473,GREY),
              ("Shared head",9066,GREY),("Full",4640,BLUE),("Random reset",12674,GREY)]):
        y=122+28*i
        note(s,20,y+14,name)
        s.rect(155,y,210,17,LIGHT,"none")
        s.rect(155,y,210*count/20480,17,col,"none")
        s.text(440,y+14,f"{100*count/20480:.2f}%",15,col,"end","bold")
    note(s,20,278,"Full cut failures 51.80% versus irreversible")
    note(s,20,300,"and 63.39% versus random. Head skip was 40.94%.")
    label(s,488,104,"B   N1-2 FAIL on committed flips",VERM)
    note(s,488,138,"Full 15,775 vs unhysteretic 3,009")
    stacked(s,488,156,430,34,[(5916,GREEN,"5,916"),(4068,GREY,"4,068"),(5791,VERM,"5,791")])
    for x,name in [(566,"Repair"),(705,"Neutral"),(839,"Regress")]:
        s.text(x,213,name,15)
    note(s,488,242,"7,345 flips above endpoint Hamming distance.")
    note(s,488,278,"Exploratory row-only replay at 5,561 flips")
    note(s,488,300,"2,560/2,560 valid, 1 hidden target recovered.")
    label(s,20,358,"C   N2-2 PASS on endpoints",GREEN)
    matrix(s,20,403,[176,120,135],[["NFE 8","MSE","Sliced W2"],
        ["Vanilla","0.018082","0.0957"],["Laminar","0.012686","0.0805"],
        ["Overdamped","0.162715","0.4694"]])
    note(s,20,539,"Mean MSE fell 29.84% with extra guard work.")
    label(s,488,358,"D   N2 smoothness diagnostics")
    matrix(s,488,403,[200,115,115],[["NFE 8","Vanilla","Laminar"],
        ["Raw skew probe","0.5598","0.8793"],["Equal-arc turn","0.003124","0.012242"],
        ["Skew fraction","0.038047","0.028857"]])
    note(s,488,539,"Raw skew and turning rose. The fraction fell.")
    return s.save("fig_04_stage2_neural_audit.svg")


def main():
    os.makedirs(OUT, exist_ok=True)
    for path in (fig_01(),fig_02(),fig_03(),fig_04()):
        need(os.path.getsize(path)>2000,path)
        print(os.path.basename(path))


if __name__ == "__main__":
    main()
