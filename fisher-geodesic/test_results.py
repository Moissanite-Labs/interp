# SPDX-License-Identifier: MIT
"""Rederive paired comparisons and budget errors without loading weights."""
import copy
from pathlib import Path
import sys
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from decoder import REVISION
from holdout import HOLDOUT
from prompts import PAIRS, TASKS
from report import HERE, load, path_win, render, steering_win
from run import LAYERS
from steering import ARMS, RADIUS, SHIFT


class ResultTests(unittest.TestCase):
    def panel(self, name):
        record = load(name)
        self.assertEqual(record["model"], "HuggingFaceTB/SmolLM2-135M")
        self.assertEqual(record["revision"], REVISION)
        self.assertTrue(0 < record["peak_MiB"] < 1.2 * 1024)
        return record[name]

    def test_paths(self):
        paths = self.panel("paths")
        self.assertEqual(list(paths), list(map(str, LAYERS)))
        for layer, row in paths.items():
            with self.subTest(layer=layer):
                raw = np.asarray(row["by_pair"])
                self.assertEqual(raw.shape, (len(PAIRS), 16))
                self.assertTrue(np.isfinite(raw).all())
                k, angle, _, accepted = raw[:, :4].T
                c = row["curvature"]
                self.assertAlmostEqual(np.median(abs(k)), c["median_abs_K"])
                self.assertEqual(int((k > 0).sum()), c["positive"])
                self.assertAlmostEqual(c["defect"], np.mean(2 * abs(np.sin(angle / 2))))
                self.assertTrue(np.all((0 <= accepted) & (accepted <= 9)))
                self.assertAlmostEqual(row["accepted"], accepted.mean())
                values = raw[:, 4:].reshape(len(PAIRS), 3, 4)
                for j, metric in enumerate(("energy", "refined_energy", "length", "js_peak")):
                    expected = [row[a][metric] for a in ("lerp", "slerp", "geo")]
                    np.testing.assert_allclose(values[:, :, j].mean(axis=0), expected, rtol=1e-9)
                    wins = values[:, 2, j] < values[:, :2, j].min(axis=1)
                    self.assertEqual(int(wins.sum()), row[metric + "_wins"])
                self.assertTrue(np.all(values[:, 2, 0] <= values[:, :2, 0].min(axis=1)))
                for j, baseline in enumerate(("lerp", "slerp")):
                    self.assertAlmostEqual(row["length_ratio_" + baseline],
                                           (values[:, 2, 2] / values[:, j, 2]).mean())

    def test_steering(self):
        tasks = self.panel("steering")
        self.assertEqual(set(tasks), set(TASKS))
        for name, task in tasks.items():
            self.assertEqual(task["n"], len(HOLDOUT[name]))
            self.assertEqual(task["calibration_failures"]["26"], {"linear": [], "slerp": []})
            for budget in ("norm", "shift"):
                self.assertEqual(set(task[budget]), set(ARMS))
                for arm, r in task[budget].items():
                    with self.subTest(task=name, budget=budget, arm=arm):
                        samples = np.array(r["by_prompt"])
                        self.assertEqual(samples.shape, (task["n"], 4))
                        self.assertTrue(np.isfinite(samples).all())
                        self.assertTrue(np.all(samples[:, 1:] >= 0))
                        keys = ("gain", "kl", "neutral_kl", "relative_norm")
                        np.testing.assert_allclose(samples.mean(axis=0), [r[k] for k in keys], rtol=1e-9)
                        self.assertTrue(0 <= r["flips"] <= task["initial_foil"] <= task["n"])
                        self.assertAlmostEqual(r["efficiency"] * r["kl"], r["gain"])
                        errors = abs(samples[:, 0] - SHIFT) if budget == "shift" else abs(samples[:, 3] - RADIUS)
                        self.assertAlmostEqual(errors.max(), r["max_error"], places=9)
                        self.assertLess(r["max_error"], 1e-4 if budget == "shift" else 1e-10)

    def test_report_and_ties(self):
        paths, steering = self.panel("paths"), self.panel("steering")
        self.assertEqual((HERE / "REPORT.md").read_text(), render(paths, steering))
        row = copy.deepcopy(paths["2"])
        row["geo"] = row["lerp"]
        self.assertFalse(path_win(row))
        panel = copy.deepcopy(steering["agreement"]["shift"])
        panel["geo"] = panel["slerp"]
        self.assertFalse(steering_win(panel))
        panel["geo"] = dict(panel["geo"], efficiency=1e7, kl=0., neutral_kl=0., max_error=1.)
        self.assertFalse(steering_win(panel))


if __name__ == "__main__":
    unittest.main()
