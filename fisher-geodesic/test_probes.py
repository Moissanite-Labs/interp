# SPDX-License-Identifier: MIT
"""Faults in two-logit trajectory probes on an offline decoder."""
import json
from pathlib import Path
import sys
import unittest

import numpy as np
from numpy.polynomial import Polynomial

sys.path.insert(0, str(Path(__file__).resolve().parent))
from decoder import REVISION
from holdout import HOLDOUT
from probes import CASES, COLUMNS, DEGREE, LIMIT, benchmark, finite_difference, predict_step, read_jets
from prompts import TASKS
from steering import SHIFT, steering_chart
from test_decoder import tiny_model


class ProbeTests(unittest.TestCase):
    def setUp(self):
        model = tiny_model()
        ctx = model.encode([[1, 2, 3], [4, 5]], [0])
        self.chart = steering_chart(model, ctx, 0, np.random.default_rng(0).normal(size=(8, 16)))
        self.labels = [1, 2]

    def test_directional_packets(self):
        v = np.random.default_rng(4).normal(size=(2, 6)) * 0.15
        t = 0.13
        packet = read_jets(self.chart, self.labels, v, np.array([-0.2, t]))[:, 1]

        def logits(u):
            return self.chart.evaluate(np.arange(2), u * v)[:, 0, self.labels]

        step = 1e-4
        lo, mid, hi = (logits(u) for u in (t-step, t, t+step))
        expected = [mid, (hi - lo) / (2 * step), (hi + lo - 2 * mid) / (2 * step**2)]
        np.testing.assert_allclose(packet, np.stack(expected, axis=1), atol=2e-7, rtol=1e-7)

    def test_surrogate_calibration(self):
        p = Polynomial([1., 7.5, -25.])
        for m in (8, 9):
            nodes = np.linspace(-LIMIT, LIMIT, m)
            packets = np.column_stack([p(nodes), np.zeros((m, 2))])
            t, missing = predict_step(finite_difference(nodes, packets))
            self.assertFalse(missing)
            self.assertAlmostEqual(t, 0.1)
        t, missing = predict_step(Polynomial([0., 3., -15.]))
        self.assertTrue(missing)
        self.assertAlmostEqual(t, 0.1)
        self.assertEqual(predict_step(Polynomial([0., 1.])), (LIMIT, True))
        self.assertEqual(predict_step(Polynomial([0.])), (0., True))

    def test_faulty_replays(self):
        with self.assertRaisesRegex(ArithmeticError, "Unmatched"):
            benchmark(self.chart, self.labels, [3, 4, 5], 21)
        # Increase the readout scale so both clean rays reach the requested shift.
        self.chart.model.final *= 5
        report = benchmark(self.chart, self.labels, [3, 4, 5], 21)
        self.assertAlmostEqual(report["reference"]["gain"], SHIFT, places=6)
        for e, m in CASES:
            case = report["cases"][f"{e}/{m}"]
            for faults in case["corrupted"]:
                self.assertEqual(len(set(faults)), e)
                self.assertTrue(set(faults).issubset(range(m)))
            if e:
                self.assertEqual(case["correct_sets"], report["n"])
                self.assertLess(case["ksy"]["gain_mae"], case["l2"]["gain_mae"])
                self.assertLess(case["ksy"]["tangent_mae"], case["l2"]["tangent_mae"])
            for arm in ("ksy", "fd", "l2"):
                values = np.asarray(case[arm]["by_prompt"])
                self.assertTrue(np.all(np.isfinite(values)))
                np.testing.assert_allclose(values.mean(axis=0), [case[arm][k] for k in COLUMNS])


class ProbeRecords(unittest.TestCase):
    def samples(self, summary, columns, n):
        data = np.asarray(summary["by_prompt"])
        self.assertEqual(data.shape, (n, len(columns)))
        self.assertTrue(np.isfinite(data).all())
        np.testing.assert_allclose(data.mean(axis=0), [summary[k] for k in columns],
                                   rtol=1e-9, atol=2e-11)
        return dict(zip(columns, data.T))

    def test_saved_replays(self):
        record = json.loads((Path(__file__).parent / "results" / "probes.json").read_text())
        self.assertEqual(record["revision"], REVISION)
        self.assertEqual(record["model"], "HuggingFaceTB/SmolLM2-135M")
        self.assertTrue(0 < record["peak_MiB"] < 1.3 * 1024)
        self.assertEqual(set(record["probes"]), set(TASKS))
        for index, name in enumerate(TASKS):
            task = record["probes"][name]
            n = len(HOLDOUT[name])
            self.assertEqual((task["n"], task["seed"], task["degree"], task["t_max"]),
                             (n, 1200 + index, DEGREE, LIMIT))
            self.assertEqual(task["columns"], list(COLUMNS))
            self.assertEqual(task["reference_columns"], ["t", "gain", "kl", "neutral_kl"])
            ref = self.samples(task["reference"], task["reference_columns"], n)
            self.assertTrue(np.all((0 < ref["t"]) & (ref["t"] <= LIMIT)))
            self.assertLess(abs(ref["gain"] - SHIFT).max(), 1e-4)
            rng = np.random.default_rng(task["seed"])
            for e, m in CASES:
                case = task["cases"][f"{e}/{m}"]
                bad = np.array([rng.choice(m, e, replace=False) for _ in range(n)])
                np.testing.assert_array_equal(case["corrupted"], bad)
                if e:
                    flagged = np.asarray(case["flagged"])
                    self.assertEqual(flagged.shape, bad.shape)
                    self.assertTrue(np.all((0 <= flagged) & (flagged < m)))
                    self.assertTrue(np.all(np.diff(np.sort(flagged), axis=1) > 0))
                    matches = np.all(np.sort(flagged) == np.sort(bad), axis=1)
                    self.assertEqual(case["correct_sets"], int(matches.sum()))
                for arm in ("ksy", "l2", "fd"):
                    with self.subTest(task=name, faults=e, arm=arm):
                        x = self.samples(case[arm], COLUMNS, n)
                        np.testing.assert_allclose(x["gain_mae"], abs(x["gain"] - SHIFT), atol=2e-11)
                        self.assertTrue(np.all(np.isin(x["no_root"], [0, 1])))
                        self.assertTrue(np.all(x["t_mae"] <= LIMIT))
                        for key in set(COLUMNS) - {"gain"}:
                            self.assertTrue(np.all(x[key] >= -1e-12), key)


if __name__ == "__main__":
    unittest.main()
