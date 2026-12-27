#!/usr/bin/env python3
"""Deterministic exact-integer witness generator for the I2 study.

Writes raw JSON and CSV witnesses under data/. It never touches the two copied
provenance files or the Lean axiom receipt. It writes no score of any kind: the
harness verdict is computed by the verifier alone. Every number written here is
computed here, by integer arithmetic only.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import sys
from pathlib import Path
from typing import Any


class GenerateError(Exception):
    pass


def check(cond: bool, message: str) -> None:
    if not cond:
        raise GenerateError(message)


def ipow(base: int, exp: int) -> int:
    check(exp >= 0, "negative exponent")
    out = 1
    for _ in range(exp):
        out *= base
    return out


def imod(a: int, m: int) -> int:
    check(m > 0, "invalid modulus")
    return divmod(a, m)[1]


def gcd2(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, imod(a, b)
    return a


def chi(x: int) -> int:
    return -1 if bin(x).count("1") & 1 else 1


def monomials(m: int, k: int) -> list:
    return [t for t in range(1 << m) if bin(t).count("1") <= k]


def kills(mu: dict, m: int, k: int) -> bool:
    for t in monomials(m, k):
        total = 0
        for x, w in mu.items():
            if x & t == t:
                total += w
        if total:
            return False
    return True


def int_rank(rows: list) -> int:
    """Fraction-free Gaussian elimination over the integers."""
    pivots: dict = {}
    for row in rows:
        v = list(row)
        for col, pivot_row in pivots.items():
            if v[col]:
                a, b = pivot_row[col], v[col]
                v = [a * p - b * q for p, q in zip(v, pivot_row)]
                g = 0
                for p in v:
                    g = gcd2(g, p)
                if g > 1:
                    v = [p // g for p in v]
        for col, p in enumerate(v):
            if p:
                pivots[col] = v
                break
    return len(pivots)


MODULUS = 1000003


def mod_rank(rows: list) -> int:
    """Rank mod a prime. It never exceeds the rank over the rationals."""
    pivots: dict = {}
    for row in rows:
        v = [imod(p, MODULUS) for p in row]
        for col in range(len(v)):
            if not v[col]:
                continue
            if col in pivots:
                f = v[col]
                v = [imod(p - f * q, MODULUS) for p, q in zip(v, pivots[col])]
            else:
                inv = 1
                base, exp = v[col], MODULUS - 2
                while exp:
                    if exp & 1:
                        inv = imod(inv * base, MODULUS)
                    base = imod(base * base, MODULUS)
                    exp >>= 1
                pivots[col] = [imod(p * inv, MODULUS) for p in v]
                break
    return len(pivots)


# --------------------------------------------------------------- exact simplex


def farkas(matrix: list, width: int) -> tuple:
    """Find a with M a >= 1, else b >= 0, b != 0 with b^T M = 0.

    Phase one of the simplex method on the dual system, with Bland's rule and
    integer pivoting. Returns ("s", a) or ("c", b).
    """
    n = len(matrix)
    m = width + 1
    total = n + m
    tab = []
    for c in range(width):
        row = [matrix[i][c] for i in range(n)] + [0] * m + [0]
        row[n + c] = 1
        tab.append(row)
    last = [1] * n + [0] * m + [1]
    last[n + width] = 1
    tab.append(last)
    obj = [-sum(tab[r][j] for r in range(m)) for j in range(n)] + [0] * m + [-1]
    tab.append(obj)
    basis = [n + r for r in range(m)]
    den = 1
    while True:
        enter = -1
        obj = tab[m]
        for j in range(total):
            if obj[j] < 0:
                enter = j
                break
        if enter < 0:
            break
        leave = -1
        for r in range(m):
            a = tab[r][enter]
            if a > 0:
                if leave < 0:
                    leave = r
                    continue
                lhs = tab[r][total] * tab[leave][enter]
                rhs = tab[leave][total] * a
                if lhs < rhs or (lhs == rhs and basis[r] < basis[leave]):
                    leave = r
        check(leave >= 0, "phase one is unbounded")
        pivot_row = tab[leave]
        p = pivot_row[enter]
        nonzero = [(j, v) for j, v in enumerate(pivot_row) if v]
        for r in range(m + 1):
            if r == leave:
                continue
            row = tab[r]
            f = row[enter]
            new = [v * p for v in row]
            if f:
                for j, v in nonzero:
                    new[j] -= f * v
            if den != 1:
                new = [v // den for v in new]
            tab[r] = new
        den = p
        basis[leave] = enter
    obj = tab[m]
    if obj[total] == 0:
        weights = [0] * n
        for r in range(m):
            if basis[r] < n:
                weights[basis[r]] = tab[r][total]
        g = 0
        for w in weights:
            g = gcd2(g, w)
        check(g > 0, "empty certificate")
        return "c", [w // g for w in weights]
    a = [obj[n + c] - den for c in range(width)]
    g = 0
    for v in a:
        g = gcd2(g, v)
    g = g or 1
    return "s", [v // g for v in a]


def decide(table: dict, m: int, k: int) -> tuple:
    """table maps point to label. ("s", {label: coefficients}) or ("c", entries)."""
    labels = sorted(set(table.values()))
    mons = monomials(m, k)
    r = len(mons)
    if len(labels) < 2:
        return "s", {lab: [0] * r for lab in labels}
    index = {lab: i - 1 for i, lab in enumerate(labels)}
    rows, keys = [], []
    for x in sorted(table):
        w = table[x]
        for b in labels:
            if b == w:
                continue
            row = [0] * (r * (len(labels) - 1))
            for h, t in enumerate(mons):
                if x & t == t:
                    if index[w] >= 0:
                        row[index[w] * r + h] = 1
                    if index[b] >= 0:
                        row[index[b] * r + h] = -1
            rows.append(row)
            keys.append((x, b))
    kind, vec = farkas(rows, r * (len(labels) - 1))
    if kind == "s":
        scores = {labels[0]: [0] * r}
        for lab in labels[1:]:
            i = index[lab]
            scores[lab] = vec[i * r : (i + 1) * r]
        check_scores(table, m, k, scores)
        return "s", scores
    cert = [[x, b, w] for (x, b), w in zip(keys, vec) if w]
    return "c", cert


def evaluate(coeffs: list, mons: list, x: int) -> int:
    return sum(c for c, t in zip(coeffs, mons) if x & t == t)


def check_scores(table: dict, m: int, k: int, scores: dict) -> None:
    mons = monomials(m, k)
    for x, w in table.items():
        best = evaluate(scores[w], mons, x)
        for lab, coeffs in scores.items():
            check(lab == w or evaluate(coeffs, mons, x) < best, "scores do not separate")


def score_record(scores: dict) -> list:
    return [[lab, scores[lab]] for lab in sorted(scores)]


# --------------------------------------------------------------------- blocks


def block_halves(m: int, k: int) -> list:
    """All (P, N) parity halves of block cubes: constants, free bits, flipped bits."""
    d = k + 1
    options = [("c", 0), ("c", 1)] + [("v", i, s) for i in range(d) for s in (0, 1)]
    found = set()
    for assignment in itertools.product(options, repeat=m):
        if len({o[1] for o in assignment if o[0] == "v"}) != d:
            continue
        halves = [0, 0]
        for u in range(1 << d):
            x = 0
            for i, o in enumerate(assignment):
                bit = o[1] if o[0] == "c" else ((u >> o[1]) & 1) ^ o[2]
                x |= bit << i
            halves[bin(u).count("1") & 1] |= 1 << x
        found.add((halves[0], halves[1]))
        found.add((halves[1], halves[0]))
    return sorted(found)


def bits(mask: int) -> list:
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]


# -------------------------------------------------------------------- circuits


def circuit_census(m: int, k: int, box: int) -> dict:
    check(m == k + 2, "census assumes m = k + 2")
    points = 1 << m
    spans: dict = {}
    oriented = set()
    for w in itertools.product(range(-box, box + 1), repeat=m):
        values = [0] * points
        for x in range(1, points):
            low = x & -x
            values[x] = values[x ^ low] + w[low.bit_length() - 1]
        for t in set(values):
            zero = 0
            for x in range(points):
                if values[x] == t:
                    zero |= 1 << x
            if zero not in spans:
                rows = [[(x >> i) & 1 for i in range(m)] + [1] for x in bits(zero)]
                spans[zero] = len(rows) >= m and int_rank(rows) == m
            if not spans[zero]:
                continue
            pos = neg = 0
            for x in range(points):
                v = (values[x] - t) * chi(x)
                if v > 0:
                    pos |= 1 << x
                elif v < 0:
                    neg |= 1 << x
            oriented.add((pos, neg))
            oriented.add((neg, pos))
    hist: dict = {}
    reps: dict = {}
    for pos, neg in sorted(oriented):
        key = (bin(pos).count("1"), bin(neg).count("1"))
        hist[key] = hist.get(key, 0) + 1
        reps.setdefault(key, (pos, neg))
    text = "".join(f"{pos}:{neg}\n" for pos, neg in sorted(oriented))
    return {
        "m": m,
        "k": k,
        "oriented_circuits": len(oriented),
        "positive_sizes": sorted({p for p, _ in hist}),
        "histogram": [[p, n, hist[(p, n)]] for p, n in sorted(hist)],
        "sha256": hashlib.sha256(text.encode("ascii")).hexdigest(),
        "representatives": [[p, n, bits(reps[(p, n)][0]), bits(reps[(p, n)][1])] for p, n in sorted(reps)],
    }


# ------------------------------------------------------------------ partitions


def growth_strings(n: int) -> list:
    out = [""]
    for _ in range(n):
        out = [s + str(c) for s in out for c in range((int(max(s)) + 2) if s else 1)]
    return out


def partition_records() -> dict:
    records = []
    infeasible = pairwise_trap = 0
    for text in growth_strings(8):
        table = {x: int(c) for x, c in enumerate(text)}
        kind, data = decide(table, 3, 1)
        if kind == "s":
            records.append({"t": text, "s": score_record(data)})
            continue
        records.append({"t": text, "c": data})
        infeasible += 1
        labels = sorted(set(table.values()))
        pairs_ok = all(
            decide({x: v for x, v in table.items() if v in (a, b)}, 3, 1)[0] == "s"
            for a, b in itertools.combinations(labels, 2)
        )
        if pairs_ok:
            pairwise_trap += 1
    return {
        "schema": "i2.partitions_3_1.v1",
        "total": len(records),
        "infeasible": infeasible,
        "pairwise_pass_jointly_fail": pairwise_trap,
        "records": records,
    }


# ------------------------------------------------------------- 00122101 witness


def witness_3_1() -> dict:
    text = "00122101"
    table = {x: int(c) for x, c in enumerate(text)}
    decisions = {}
    for mask in range(256):
        decisions[mask] = decide({x: table[x] for x in bits(mask)}, 3, 1)
    bad = [s for s in decisions if decisions[s][0] == "c"]
    minimal = [s for s in bad if not any(t != s and t & s == t for t in bad)]
    good = [s for s in decisions if decisions[s][0] == "s"]
    maximal = [s for s in good if not any(t != s and t & s == s for t in good)]
    disjoint = 0
    for size in range(1, len(minimal) + 1):
        for chosen in itertools.combinations(minimal, size):
            if all(a & b == 0 for a, b in itertools.combinations(chosen, 2)):
                disjoint = max(disjoint, size)
    repair = min(8 - bin(s).count("1") for s in good)
    # Four labels on four edges of a Gray cycle: every pair separates, all four do not.
    groups = ((0, 5), (1, 2), (3, 6), (4, 7))
    four = {x: j for j, group in enumerate(groups) for x in group}
    kind, cert = decide(four, 3, 1)
    check(kind == "c", "four-label table must be infeasible")
    for x in range(8):
        check(decide({y: v for y, v in four.items() if y != x}, 3, 1)[0] == "s", "four-label table is not critical")
    return {
        "schema": "i2.witness_3_1.v1",
        "four_label": {"table": "".join(str(four[x]) for x in range(8)), "c": cert},
        "table": text,
        "minimal_obstructions": [{"points": bits(s), "c": decisions[s][1]} for s in sorted(minimal)],
        "maximal_feasible": [{"points": bits(s), "s": score_record(decisions[s][1])} for s in sorted(maximal)],
        "repair": repair,
        "packing": disjoint,
    }


# ----------------------------------------------------------- (5,2) eight labels


EIGHT_CLASSES = (
    (0, 12, 20, 24), (1, 13, 21, 25), (2, 14, 22, 26), (3, 15, 23, 27),
    (4, 10, 18, 28), (5, 11, 17, 31), (6, 8, 19, 29), (7, 9, 16, 30),
)


def feasible_5_2() -> dict:
    table = {x: j for j, group in enumerate(EIGHT_CLASSES) for x in group}
    kind, scores = decide(table, 5, 2)
    check(kind == "s", "eight-class table must be feasible")
    halves = block_halves(5, 2)
    local = []
    for j, group in enumerate(EIGHT_CLASSES):
        wins = sum(1 << x for x in group)
        found = [p for p, n in halves if p & wins == p]
        check(len(found) > 0, "a label has no candidate half")
        local.append([j, bits(found[0])])
    return {
        "schema": "i2.feasible_5_2.v1",
        "table": [table[x] for x in range(32)],
        "scores": score_record(scores),
        "candidate_halves": local,
    }


# ------------------------------------------------------------------ Gray cycles


def gray_faces(m: int, k: int, hole: int) -> list:
    """Face values per edge j: (values at g_j, values at g_{j+1}), already signed."""
    r = m - k
    n = 1 << r
    block = 1 << k
    cycle = [i ^ (i >> 1) for i in range(n)]
    carry = 0
    out = []
    for j in range(n):
        v, v_next = cycle[j], cycle[imod(j + 1, n)]
        start = [(1 - (1 << m)) if t + block * v == hole else 1 for t in range(block)]
        start[0] += carry
        carry = sum(start)
        end = [-carry] + [0] * (block - 1)
        sign = -1 if j & 1 else 1
        out.append([
            [chi(t + block * v) * sign * c for t, c in enumerate(start)],
            [chi(t + block * v_next) * sign * c for t, c in enumerate(end)],
        ])
    check(carry == 0, "carry does not close")
    return out


def gray_records() -> dict:
    cases = []
    for m in range(2, 9):
        for k in range(1, m):
            r = m - k
            n = 1 << r
            block = 1 << k
            cycle = [i ^ (i >> 1) for i in range(n)]
            winners = [-1] * (1 << m)
            for j in range(n):
                for v in (cycle[j], cycle[imod(j + 1, n)]):
                    for t in range(block):
                        x = t + block * v
                        if (bin(x).count("1") & 1) == (j & 1):
                            winners[x] = j
            check(min(winners) >= 0, "corner without winner")
            digest = hashlib.sha256()
            explicit = []
            for hole in range(1 << m):
                faces = gray_faces(m, k, hole)
                digest.update((json.dumps([hole, faces], separators=(",", ":")) + "\n").encode("ascii"))
                if m <= 5:
                    explicit.append(faces)
            case = {
                "m": m,
                "k": k,
                "cycle": cycle,
                "winners": winners,
                "labels": n,
                "deletions": 1 << m,
                "penalty": 3 * (1 << m),
                "faces_sha256": digest.hexdigest(),
            }
            if m <= 5:
                case["faces"] = explicit
            cases.append(case)
    return {
        "schema": "i2.gray_cycles.v1",
        "cases": cases,
        "total_deletions": sum(c["deletions"] for c in cases),
    }


# --------------------------------------------------------------- lifted squares


BASE_PLUS = (0, 8, 13, 14)
BASE_MINUS = (1, 4, 10, 12)
BASE_SQUARES = (((0, 13), (1, 12)), ((8, 14), (10, 12)), ((0, 14), (4, 10)))


def lifted_case(k: int) -> dict:
    m = k + 3
    copies = 1 << (k - 1)
    points = sorted(s + 16 * z for z in range(copies) for s in BASE_PLUS + BASE_MINUS)
    values = []
    for x in range(1 << m):
        a, b, c = x & 1, (x >> 1) & 1, (x >> 2) & 1
        z = x >> 4
        inner = (copies if z == 0 else 0)
        values.append(
            chi(z) * (-3 + 2 * a + 2 * b + 2 * c)
            + 4 * (1 - a - b - c + a * c + b * c) * (chi(z) - inner)
        )
    coeffs = list(values)
    for i in range(m):
        for x in range(1 << m):
            if (x >> i) & 1:
                coeffs[x] -= coeffs[x ^ (1 << i)]
    errors = []
    for x in points:
        desired = chi(x >> 4) * (1 if imod(x, 16) in BASE_PLUS else -1)
        if values[x] * desired <= 0:
            errors.append(x)
    squares = []
    for plus, minus in BASE_SQUARES:
        mu = {s + 16 * z: chi(z) for z in range(copies) for s in plus}
        mu.update({s + 16 * z: -chi(z) for z in range(copies) for s in minus})
        check(kills(mu, m, k), "lifted square does not kill order k")
        squares.append(mu)
    supports = [set(mu) for mu in squares]
    private = [min(s - {x for t in supports if t is not s for x in t}) for s in supports]
    rows = [[1 if x & t == t else 0 for t in monomials(m, k)] for x in points]
    rank = mod_rank(rows)
    check(rank == len(points) - 3, "unexpected rank")
    return {
        "k": k,
        "m": m,
        "observed": len(points),
        "wins_per_label": len(points) // 2,
        "polynomial": [[t, c] for t, c in enumerate(coeffs) if c],
        "errors": errors,
        "squares": [[[x, mu[x]] for x in sorted(mu)] for mu in squares],
        "private_points": private,
        "rank": rank,
        "nullity": len(points) - rank,
        "repair": len(errors),
        "packing": 1,
    }


def lifted_records() -> dict:
    return {"schema": "i2.lifted_squares.v1", "cases": [lifted_case(k) for k in range(1, 7)]}


# ------------------------------------------------------------------------- rays


def affine_parity(m: int, weights: list, shift: int) -> dict:
    out = {}
    for x in range(1 << m):
        v = chi(x) * (sum(w for i, w in enumerate(weights) if (x >> i) & 1) - shift)
        if v:
            out[x] = v
    return out


def sign_counts(mu: dict) -> list:
    return [sum(1 for v in mu.values() if v > 0), sum(1 for v in mu.values() if v < 0)]


def support_rank(mu: dict, m: int, k: int) -> int:
    mons = monomials(m, k)
    return mod_rank([[1 if x & t == t else 0 for t in mons] for x in sorted(mu)])


def rays_records() -> dict:
    shared = []
    for k in (2, 3, 4):
        m = k + 2
        rays = []
        for shift in (2, 3):
            mu = affine_parity(m, [1] * m, shift)
            check(kills(mu, m, k), "ray does not kill order k")
            rays.append({
                "shift": shift,
                "mu": [[x, mu[x]] for x in sorted(mu)],
                "counts": sign_counts(mu),
                "rank": support_rank(mu, m, k),
            })
        positive = sorted(x for x, v in rays[0]["mu"] if v > 0)
        check(positive == sorted(x for x, v in rays[1]["mu"] if v > 0), "positive sets differ")
        shared.append({"k": k, "m": m, "shared_positive": positive, "shared_count": len(positive), "rays": rays})
    breaks = []
    for mu in ({0: 2, 7: 1, 1: -1, 2: -1, 4: -1}, {0: 1, 7: 1, 1: -1, 6: -1}):
        check(kills(mu, 3, 1), "k=1 array does not kill order 1")
        breaks.append([[x, mu[x]] for x in sorted(mu)])
    families = []
    for k in range(2, 6):
        for active, shift in ((3, 1), (4, 2), (5, 2)):
            if active > k + 2 or (active == 5 and k < 3):
                continue
            m = k + 2
            mu = affine_parity(m, [1] * active + [0] * (m - active), shift)
            check(kills(mu, m, k), "family array does not kill order k")
            families.append({
                "k": k,
                "active": active,
                "shift": shift,
                "counts": sign_counts(mu),
                "rank": support_rank(mu, m, k),
                "support": len(mu),
            })
    return {"schema": "i2.rays.v1", "shared_positive": shared, "k1_uniqueness_break": breaks, "families": families}


# --------------------------------------------------------------------- spectrum


def spectrum_records() -> dict:
    witnesses = []
    for weights, shift, orientation in (
        ([2, 2, 2, 2, 3, 3, 3], 8, -1),
        ([0, 1, 1, 1, 1, 1, 1, 1], 3, 1),
        ([0, 0, 1, 1, 1, 1, 1, 1, 1], 3, 1),
    ):
        m = len(weights)
        k = m - 2
        mu = {x: orientation * v for x, v in affine_parity(m, weights, shift).items()}
        check(kills(mu, m, k), "spectrum witness does not kill order k")
        p, n = sign_counts(mu)
        listed = sorted({1 << k} | {3 * (1 << (k - 1)) - (1 << i) for i in range(k)})
        check(p < 3 * (1 << (k - 1)) and p not in listed, "witness does not falsify the list")
        witnesses.append({
            "weights": weights,
            "shift": shift,
            "orientation": orientation,
            "k": k,
            "positive": p,
            "negative": n,
            "guessed_list": listed,
        })
    # Exact on a bounded box: k = 4, parity times affine on 6 bits, weights 0..6.
    sizes = set()
    for weights in itertools.combinations_with_replacement(range(7), 6):
        values = [sum(w for i, w in enumerate(weights) if (x >> i) & 1) for x in range(64)]
        for shift in range(sum(weights) + 1):
            plus = minus = 0
            for x in range(64):
                v = (values[x] - shift) * chi(x)
                if v > 0:
                    plus += 1
                elif v < 0:
                    minus += 1
            for p in (plus, minus):
                if 0 < p < 22:
                    sizes.add(p)
    return {
        "schema": "i2.spectrum.v1",
        "falsified": witnesses,
        "box_k4": {"max_weight": 6, "bits": 6, "positive_sizes_below_22": sorted(sizes)},
    }


# ----------------------------------------------------------------------- facial


def null_basis(rows: list, width: int) -> list:
    """Integer basis of {v : row . v = 0 for every row}."""
    basis = [[1 if i == j else 0 for i in range(width)] for j in range(width)]
    for row in rows:
        dots = [sum(a * b for a, b in zip(row, v)) for v in basis]
        lead = next((i for i, d in enumerate(dots) if d), None)
        if lead is None:
            continue
        kept = []
        for i, v in enumerate(basis):
            if i == lead:
                continue
            new = [dots[lead] * a - dots[i] * b for a, b in zip(v, basis[lead])]
            g = 0
            for a in new:
                g = gcd2(g, a)
            kept.append([a // g for a in new])
        basis = kept
    return basis


def facial_records() -> dict:
    mons = monomials(4, 2)
    rows = [[1 if x & t == t else 0 for t in mons] for x in range(16)]
    halves = {p: n for p, n in block_halves(4, 2) if bin(p).count("1") == 4}
    records = []
    faces = 0
    for chosen in itertools.combinations(range(16), 4):
        mask = sum(1 << x for x in chosen)
        if mask in halves:
            records.append({"y": list(chosen), "n": bits(halves[mask])})
            continue
        basis = null_basis([rows[x] for x in chosen], len(mons))
        matrix = [
            [sum(a * b for a, b in zip(rows[x], v)) for v in basis] for x in range(16) if x not in chosen
        ]
        kind, z = farkas(matrix, len(basis))
        check(kind == "s", "expected a face")
        f = [sum(z[j] * v[i] for j, v in enumerate(basis)) for i in range(len(mons))]
        records.append({"y": list(chosen), "f": f})
        faces += 1
    return {
        "schema": "i2.facial_4_2.v1",
        "tests": len(records),
        "faces": faces,
        "non_faces": len(records) - faces,
        "records": records,
    }


# ---------------------------------------------------------------- repair tables


def parity_component(points: list, parity_of: list, labels: tuple) -> tuple:
    """Two labels split a cube by parity. Returns (table, certificate)."""
    table = {x: labels[0] if parity_of[i] == 0 else labels[1] for i, x in enumerate(points)}
    cert = [[x, labels[1] if table[x] == labels[0] else labels[0], 1] for x in sorted(table)]
    return table, cert


def quadrant(q: int, labels: tuple) -> tuple:
    return parity_component([t + 8 * q for t in range(8)], [bin(t).count("1") & 1 for t in range(8)], labels)


def gray_component(m: int, k: int, offset: int, first: int) -> tuple:
    n = 1 << (m - k)
    block = 1 << k
    cycle = [i ^ (i >> 1) for i in range(n)]
    table, cert = {}, []
    for x in range(1 << m):
        v = x // block
        active = [j for j in range(n) if v in (cycle[j], cycle[imod(j + 1, n)])]
        win = next(j for j in active if (j & 1) == (bin(x).count("1") & 1))
        lose = next(j for j in active if j != win)
        table[offset + x] = first + win
        cert.append([offset + x, first + lose, 1])
    return table, cert


def repair_case(name: str, components: list, extra: dict) -> dict:
    table = dict(extra)
    for part, _ in components:
        check(not set(part) & set(table), "components overlap")
        table.update(part)
    certs = [sorted(cert) for _, cert in components]
    wins: dict = {}
    for x, lab in table.items():
        wins[lab] = wins.get(lab, 0) + 1
    check(all(v < 5 for v in wins.values()), "a label wins too many points")
    costs = {x: imod(5 * x + 3, 11) for x in table}

    def solve(deleted: list) -> dict:
        rest = {x: v for x, v in table.items() if x not in deleted}
        kind, scores = decide(rest, 5, 2)
        check(kind == "s", "deleting one core point per component must restore scores")
        return scores

    hamming = [min(e[0] for e in cert) for cert in certs]
    weighted = [min((costs[e[0]], e[0]) for e in cert)[1] for cert in certs]
    hamming_scores = solve(hamming)
    weighted_scores = hamming_scores if weighted == hamming else solve(weighted)
    return {
        "name": name,
        "m": 5,
        "k": 2,
        "table": [[x, table[x]] for x in sorted(table)],
        "obstructions": certs,
        "h": len(certs),
        "hamming_deleted": hamming,
        "hamming_scores": score_record(hamming_scores),
        "costs": [[x, costs[x]] for x in sorted(costs)],
        "weighted_deleted": weighted,
        "weighted_scores": score_record(weighted_scores),
        "weighted_cost": sum(costs[x] for x in weighted),
    }


def repair_records() -> dict:
    # One corner of a Gray table is unobserved, so no core is left although seven labels keep a ray.
    open_cycle, _ = gray_component(5, 2, 0, 0)
    cases = [repair_case("h0_gray_minus_corner", [], {x: v for x, v in open_cycle.items() if x != 0})]
    cases.append(repair_case("h1_gray_eight", [gray_component(5, 2, 0, 0)], {}))
    # A core on x1 = x0, x2 = 0 plus an inactive label that sends mass into it.
    core_points = [a + 2 * a + 8 * b + 16 * c for c in (0, 1) for b in (0, 1) for a in (0, 1)]
    core_parity = [(i & 1) ^ ((i >> 1) & 1) ^ ((i >> 2) & 1) for i in range(8)]
    core = parity_component(core_points, core_parity, (0, 1))
    feeder = {1: 2, 2: 2, 4: 2, 7: 2, 5: 3, 6: 3}
    cases.append(repair_case("h1_inactive_feeder", [core], feeder))
    cases.append(repair_case("h2_two_gray_fours", [gray_component(4, 2, 0, 0), gray_component(4, 2, 16, 4)], {}))
    filler = {t + 24: 6 + (t & 1) for t in range(8)}
    cases.append(repair_case("h3_three_squares", [quadrant(q, (2 * q, 2 * q + 1)) for q in range(3)], filler))
    cases.append(repair_case("h4_four_squares", [quadrant(q, (2 * q, 2 * q + 1)) for q in range(4)], {}))
    return {"schema": "i2.repair_tables.v1", "cases": cases}


# ------------------------------------------------------------------------- main


def encode(payload: Any) -> Any:
    return (json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("ascii")


def build() -> dict:
    census = [circuit_census(4, 2, 3), circuit_census(5, 3, 5)]
    csv_lines = ["m,k,positive,negative,oriented_circuits"]
    for c in census:
        csv_lines += [f"{c['m']},{c['k']},{p},{n},{count}" for p, n, count in c["histogram"]]
    return {
        "i2_circuit_census.json": encode({"schema": "i2.circuit_census.v1", "cases": census}),
        "i2_circuit_census.csv": ("\n".join(csv_lines) + "\n").encode("ascii"),
        "i2_partitions_3_1.json": encode(partition_records()),
        "i2_witness_3_1.json": encode(witness_3_1()),
        "i2_feasible_5_2.json": encode(feasible_5_2()),
        "i2_gray_cycles.json": encode(gray_records()),
        "i2_lifted_squares.json": encode(lifted_records()),
        "i2_rays.json": encode(rays_records()),
        "i2_spectrum.json": encode(spectrum_records()),
        "i2_facial_4_2.json": encode(facial_records()),
        "i2_repair_tables.json": encode(repair_records()),
    }


def main() -> int:
    data_dir = Path(__file__).resolve().parent.parent.joinpath("data")
    data_dir.mkdir(exist_ok=True)
    for name, raw in build().items():
        data_dir.joinpath(name).write_bytes(raw)
        sys.stdout.write(f"{name} {len(raw)} {hashlib.sha256(raw).hexdigest()}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
