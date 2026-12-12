#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Small-grid corruption experiment. Each count covers all coefficients."""
import argparse
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import numpy as np

from ksy_packets import DecodeError, decode_exact, fit, radius
from records import encode


SEED = 1027
TRIALS = 16
TOL = 1e-7


def jets(x, coef):
    """Horner evaluation independent of the decoder's test matrices."""
    y = np.zeros((len(x), 3), dtype=object)
    for c in reversed(coef):
        y[:, 2] = x*y[:, 2] + y[:, 1]
        y[:, 1] = x*y[:, 1] + y[:, 0]
        y[:, 0] = x*y[:, 0] + c
    return y


def splice(x, coef, errors):
    """Make the last e packets agree with a nearby competing codeword."""
    r = min(len(x) - errors, (len(coef)-1) // 3)
    delta = [Fraction(1)]
    for node in x[:r]:
        for _ in range(3):
            delta = np.convolve(delta, [-node, 1])
    other = np.array(coef, dtype=object)
    other[:len(delta)] += delta
    y = jets(x, coef)
    y[-errors:] = jets(x[-errors:], other)
    return y


def hit(method, x, y, coef, errors):
    k = len(coef) - 1
    try:
        if method in ("exact", "rs"):
            pred = decode_exact(x, y if method == "exact" else y[:, :1], k, errors)
            return int(np.array_equal(pred, coef))
        budget = 0 if method in ("l2", "huber") else errors
        pred = fit(x, y, k, budget, method)
        return int(np.max(abs(pred - coef.astype(float))) <= TOL)
    except DecodeError:
        return 0


def panel(m, k, rng):
    x = np.array([Fraction(2*i, m-1)-1 for i in range(m)])
    methods = ("exact", "rs", "wb", "consensus", "l2", "huber")
    hits = {key: [] for key in (*methods, "splice")}
    for errors in range(1, 6):
        counts = dict.fromkeys(methods, 0)
        for _ in range(TRIALS):
            coef = np.array([Fraction(int(v), 3) for v in rng.integers(1, 10, size=k+1)])
            coef *= rng.choice([-1, 1], k+1).astype(object)
            y = jets(x, coef)
            bad = rng.choice(m, errors, replace=False)
            spikes = rng.integers(10, 100, size=(errors, 3)) * rng.choice([-1, 1], (errors, 3))
            y[bad] += spikes.astype(object)
            for key in methods:
                counts[key] += hit(key, x, y, coef, errors)
        if errors > radius(m, k):
            counts["wb"] = None
        for key, count in counts.items():
            hits[key].append(count)
        hits["splice"].append(hit("exact", x, splice(x, coef, errors), coef, errors))
    return dict(m=m, k=k, radius=radius(m, k), requested=(3*m-k-1)//4,
                rs_radius=radius(m, k, 1), **hits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rng = np.random.default_rng(SEED)
    runs = []
    for m, k in product((5, 7, 9), (4, 6, 8)):
        runs.append(panel(m, k, rng))
        print(runs[-1], flush=True)
    args.output.write_text(encode(dict(seed=SEED, trials=TRIALS, tolerance=TOL, runs=runs)))


if __name__ == "__main__":
    main()
