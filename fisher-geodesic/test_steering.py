# SPDX-License-Identifier: MIT
"""Matched interventions and controls on the offline decoder."""
from pathlib import Path
import sys
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pullback import Chart, fisher, frame
from steering import (ARMS, RADIUS, acceleration, benchmark, interventions, kl,
                      solve, steering_chart)
from test_decoder import tiny_model


class SteeringTests(unittest.TestCase):
    def setUp(self):
        self.model = tiny_model()
        self.ctx = self.model.encode([[1, 2, 3], [4, 5]], [0])
        self.contrasts = np.random.default_rng(0).normal(size=(8, 16))
        self.labels = [1, 2]

    def test_mask(self):
        before = np.array([[0., 0., 1., 2., 0.]])
        after = before.copy()
        after[:, self.labels] += 100
        self.assertEqual(float(kl(before, after, [0, 3, 4])[0]), 0.)
        self.assertGreater(float(kl(before, after, slice(None))[0]), 1.)

    def test_connection_contraction(self):
        rows = np.arange(2)
        origin = self.ctx.states[0]
        chart = Chart(self.model, self.ctx, 0, frame([origin, np.roll(origin, 1, axis=1)]))
        x = np.zeros((2, 2))
        z = chart.evaluate(rows, x, 2)
        g, lower = fisher(z, 2, chart.ridge)
        v = np.array([[0.3, -0.4], [0.5, 0.7]])
        expected = -solve(g, np.einsum("bijk,bi,bj->bk", lower, v, v))
        actual = acceleration(chart, rows, x, z[:, :3], g, v)
        np.testing.assert_allclose(actual, expected, atol=1e-12, rtol=0)

    def test_matched_controls(self):
        chart = steering_chart(self.model, self.ctx, 0, self.contrasts)
        rows = np.arange(2)
        z = chart.evaluate(rows, np.zeros((2, 6)), 1)
        for arm, x, _ in interventions(chart, rows, self.labels, z, "norm"):
            h = chart.embed(rows, x)
            np.testing.assert_allclose(np.linalg.norm(h - chart.origin, axis=1), RADIUS * chart.scale)
            if arm == "slerp":
                np.testing.assert_allclose(np.linalg.norm(h, axis=1), chart.scale, atol=1e-12, rtol=0)
        report = benchmark(self.model, self.ctx, 0, self.contrasts, self.labels, [3, 4, 5])
        self.assertEqual(set(ARMS), set(report["shift"]))
        for arm in ARMS:
            self.assertLess(report["shift"][arm]["max_error"], 1e-5)
            self.assertLess(report["norm"][arm]["max_error"], 1e-11)
            self.assertGreater(report["shift"][arm]["neutral_kl"], 0.)

    def test_unattainable_shift(self):
        contrasts = np.random.default_rng(1).normal(size=(8, 16))
        with self.assertRaisesRegex(ArithmeticError, "unmatched"):
            benchmark(self.model, self.ctx, 0, contrasts, self.labels, [3, 4, 5])


if __name__ == "__main__":
    unittest.main()
