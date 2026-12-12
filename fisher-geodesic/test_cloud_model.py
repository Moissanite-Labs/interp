# SPDX-License-Identifier: MIT
"""Exercise both cloud objectives on the offline grouped-query decoder."""
from pathlib import Path
import sys
import tempfile
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cloud_lattice import distance
from cloud_paths import CloudPenalty, audit
from cloud_steering import MU, benchmark, neutral_gap, variation
from native import Native
from paths import baselines
from pullback import Chart, action, frame
from steering import kl, steering_chart
from test_decoder import tiny_model


class CloudModelTests(unittest.TestCase):
    def test_path_objective(self):
        model = tiny_model()
        ctx = model.encode([[1, 2, 3], [4, 5], [5, 6], [7, 2]], [0])
        a, b = np.split(ctx.states[0], 2)
        chart = Chart(model, ctx, 0, frame([b - a, a]))
        x, _ = baselines(chart, b, 8)
        g, _ = chart.geometry(x[:, [0, -1]])
        penalty = CloudPenalty(g, 8)
        value, _, mid, grad = action(chart, x, penalty)
        cost = (distance(mid, penalty.targets)**2).sum(axis=1) / 128
        np.testing.assert_allclose(value - action(chart, x)[0], cost, atol=1e-13)
        step = 1e-6 * np.random.default_rng(45).normal(size=x.shape)
        step[:, [0, -1]] = 0
        change = action(chart, x + step, penalty)[0] - action(chart, x - step, penalty)[0]
        expected = 2 * (grad * step[:, 1:-1]).sum(axis=(1, 2))
        np.testing.assert_allclose(change, expected, rtol=1e-7, atol=1e-15)
        with tempfile.TemporaryDirectory() as tmp:
            result = audit(model, ctx, 0, np.array([[1, 2], [3, 4]]), Native(Path(tmp)))
        def objective(arm):
            y = np.asarray(result[arm]["by_pair"])
            return y[:, 0] + y[:, 5] / 16
        self.assertTrue(np.all(objective("cloud") <= np.minimum(objective("lerp"), objective("slerp"))))

    def test_gap_gradient_and_gauge(self):
        rng = np.random.default_rng(90)
        base = rng.normal(size=(3, 20))
        z = rng.normal(size=(3, 5, 20))
        neutral = [6, 7, 8, 9, 10]
        mask = np.arange(20) >= 2
        grad, metric = variation(base, z, mask, neutral, MU, 1.)
        np.linalg.cholesky(metric)

        def objective(edited):
            return kl(base, edited, mask) + MU * neutral_gap(base[:, neutral], edited[:, neutral])

        for i in range(4):
            step = 2e-5 * z[:, i+1]
            diff = objective(z[:, 0] + step) - objective(z[:, 0] - step)
            np.testing.assert_allclose(grad[:, i], diff / 4e-5, rtol=1e-7, atol=1e-9)
        np.testing.assert_allclose(objective(z[:, 0]), objective(z[:, 0] + 4), atol=1e-13)
        np.testing.assert_allclose(neutral_gap(base, base + 1), 0, atol=1e-13)
        # A vanishing baseline mass must not trigger a reciprocal overflow.
        np.testing.assert_allclose(neutral_gap(np.array([[0., -1000.]]), np.zeros((1, 2))), 0)

    def test_steering(self):
        model = tiny_model()
        ctx = model.encode([[1, 2, 3], [4, 5]], [0])
        chart = steering_chart(model, ctx, 0, np.random.default_rng(0).normal(size=(8, 16)))
        panel = benchmark(chart, [1, 2], [3, 4, 5])["shift"]
        self.assertLess(panel["cloud"]["gap"], panel["masked"]["gap"])
        self.assertLess(panel["cloud"]["max_error"], 1e-5)
        tuned = benchmark(chart, [1, 2], [3, 4, 5], calibration=chart)
        self.assertEqual(tuned["shift"]["fixed"], panel["cloud"])
        self.assertEqual(tuned["shift"]["cloud"], tuned["calibration"][str(tuned["mu"])])
        with self.assertRaises(ValueError):
            benchmark(chart, [1, 2], [2, 3])


if __name__ == "__main__":
    unittest.main()
