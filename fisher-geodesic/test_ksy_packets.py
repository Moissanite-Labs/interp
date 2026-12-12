# SPDX-License-Identifier: MIT
"""Whole-node faults, short intervals, nonminimal locators and ties."""
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import sys
import unittest

import numpy as np


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bench_packets import SEED, TOL, TRIALS, jets, panel, splice
from ksy_packets import DecodeError, decode_exact, fit, radius, scores


class PacketTests(unittest.TestCase):
    def test_exact_and_numeric_welch_berlekamp(self):
        for m, k in product((5, 7, 9), (4, 6, 8)):
            x = np.array([Fraction(i, m//2) for i in range(-(m//2), m//2 + 1)])
            coef = np.array([Fraction((-1)**i, i+3) for i in range(k+1)])
            e = radius(m, k)
            y = jets(x, coef)
            y[1:2*e:2] += [17, -42, 23]
            with self.subTest(m=m, k=k):
                np.testing.assert_array_equal(decode_exact(x, y, k, e), coef)
                for method in ("wb", "consensus"):
                    pred = fit(x, y, k, e, method)
                    np.testing.assert_allclose(pred, coef.astype(float), atol=1e-9, rtol=0)

    def test_unused_budget_and_partial_faults(self):
        x = np.arange(-4, 5)
        coef = np.array([3, 0, 5, 0, -9])
        y = jets(x, coef)
        y[2, 2] += Fraction(5, 7)
        # Only the highest coefficient is bad. There are many valid locators.
        np.testing.assert_array_equal(decode_exact(x, y, 4, 3), coef)
        np.testing.assert_allclose(fit(x, y, 4, 3, "wb"), coef, atol=1e-10)
        y[3, 0] += 5
        np.testing.assert_array_equal(decode_exact(x, y[:, :1], 4, 2), coef)
        with self.assertRaises(DecodeError):
            decode_exact(x[:5], y[:5, :1], 6)

    def test_indistinguishable_packets(self):
        # p and p + t^3 coincide to order two at zero. Two packets from
        # each on the remaining four nodes make two faults ambiguous.
        x = np.arange(5)
        p = np.array([1, 0, 0, 0, 1])
        y = splice(x, p, 2)
        for c in (p, p + [0, 0, 0, 1, 0]):
            self.assertEqual(np.count_nonzero((jets(x, c) != y).any(axis=1)), 2)
        self.assertEqual(radius(5, 4), 1)
        with self.assertRaisesRegex(DecodeError, "ambiguous"):
            decode_exact(x, y, 4, 2)
        with self.assertRaises(DecodeError):
            decode_exact(x, y, 4, 1)
        with self.assertRaises(DecodeError):
            fit(x, y, 4, 2, "wb")

    def test_native_trimmed_fit_matches_enumeration(self):
        rng = np.random.default_rng(193)
        x = np.linspace(-.25, .25, 8)
        y = jets(x, np.arange(7)).astype(float) + rng.normal(size=(8, 3)) * .01
        y[[2, 7]] += 5
        # Keep derivative units fixed across subsets by working on normalized nodes.
        scaled = y * [1, .25, .25**2]
        design = np.stack([jets(4*x, v) for v in np.eye(7)], axis=2).astype(float)
        candidates = []
        for subset in combinations(range(8), 6):
            keep = list(subset)
            a, b = design[keep].reshape(-1, 7), scaled[keep].ravel()
            coef = np.linalg.lstsq(a, b, rcond=None)[0] * 4.**np.arange(7)
            candidates.append((np.linalg.norm(scores(x, y, coef)[keep]), coef))
        pred = fit(x, y, 6, 2)
        np.testing.assert_allclose(pred, min(candidates, key=lambda p: p[0])[1], atol=1e-8)
        np.testing.assert_array_equal(np.sort(np.argsort(scores(x, y, pred))[-2:]), [2, 7])

    def test_invalid_inputs(self):
        for x in ([1, 2, 2], [0, np.nan, 2], [0, 1], [[0, 1, 2]]):
            with self.assertRaises(ValueError):
                fit(x, np.ones((3, 3)), 3)
        with self.assertRaises(ValueError):
            fit([1, 2], np.ones((2, 2)), 3)
        with self.assertRaises(DecodeError):
            fit(np.arange(5), np.ones((5, 3)), 8, 2)
        with self.assertRaises(ValueError):
            fit(np.arange(17), np.ones((17, 3)), 2, 2)
        with self.assertRaises(ValueError):
            decode_exact([1, 2, 2], np.ones((3, 3)), 1, 1)

    def test_phase_diagram(self):
        data = json.loads((HERE / "results" / "packets.json").read_text())
        self.assertEqual((data["seed"], data["tolerance"], data["trials"]), (SEED, TOL, TRIALS))
        self.assertEqual(data["runs"][0], panel(5, 4, np.random.default_rng(SEED)))
        grid = list(product((5, 7, 9), (4, 6, 8)))
        self.assertEqual([(a["m"], a["k"]) for a in data["runs"]], grid)
        for a in data["runs"]:
            m, k = a["m"], a["k"]
            e = radius(m, k)
            self.assertEqual(a["radius"], e)
            self.assertEqual(a["requested"], (3*m-k-1)//4)
            self.assertEqual(a["rs_radius"], radius(m, k, 1))
            self.assertEqual(a["splice"], [1]*e + [0]*(5-e))
            self.assertEqual(a["wb"], [TRIALS]*e + [None]*(5-e))
            self.assertEqual(a["exact"][:e], [TRIALS]*e)
            for key in ("exact", "rs", "consensus", "l2", "huber"):
                self.assertEqual(len(a[key]), 5)
                self.assertTrue(all(0 <= n <= TRIALS for n in a[key]))


if __name__ == "__main__":
    unittest.main()
