# SPDX-License-Identifier: MIT
"""Replay the comparisons from aggregate and per-prompt records."""
from pathlib import Path
import sys
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cloud_steering import GRID, MU
from decoder import REVISION
from holdout import HOLDOUT
from prompts import PAIRS, TASKS
from report import HERE, PATH_CRITERIA, load
from report_cloud import tables
from run import LAYERS
from steering import SHIFT


class RecordTests(unittest.TestCase):
    def panel(self, name):
        r = load(name)
        self.assertEqual(r["model"], "HuggingFaceTB/SmolLM2-135M")
        self.assertEqual(r["revision"], REVISION)
        self.assertTrue(0 < r["peak_MiB"] < 1.3 * 1024)
        return r[name]

    def samples(self, row, count, keys):
        x = np.array(row["by_pair"] if "by_pair" in row else row["by_prompt"])
        self.assertEqual(x.shape, (count, len(keys)))
        self.assertTrue(np.isfinite(x).all())
        np.testing.assert_allclose(x.mean(axis=0), [row[k] for k in keys], rtol=1e-9, atol=1e-13)
        return x

    def test_paths(self):
        original = load("paths")["paths"]
        records = self.panel("cloud_paths")
        self.assertEqual(list(records), list(map(str, LAYERS)))
        for layer, record in records.items():
            accepted = np.array(record["accepted"])
            self.assertEqual(accepted.shape, (len(PAIRS),))
            self.assertTrue(np.all((0 <= accepted) & (accepted <= 9)))
            objectives = {}
            for name in ("geo", "lerp", "slerp", "cloud"):
                row = record[name]
                x = self.samples(row, len(PAIRS), (*PATH_CRITERIA, "cloud_mse", "volume_mae"))
                self.assertTrue(np.all(x[:, [0, 1, 2, 3, 5, 6]] >= 0))
                objectives[name] = x[:, 0] + x[:, 5] / 16
                if name != "cloud":
                    for key in PATH_CRITERIA:
                        self.assertAlmostEqual(original[layer][name][key], row[key], places=8)
            bound = np.minimum(objectives["lerp"], objectives["slerp"])
            self.assertTrue(np.all(objectives["cloud"] <= bound + 1e-10))

    def test_steering(self):
        original = load("steering")["steering"]
        records = self.panel("cloud_steering")
        self.assertEqual(set(records), set(TASKS))
        for task, record in records.items():
            self.assertEqual(record["n"], len(HOLDOUT[task]))
            self.assertEqual(record["labels"], original[task]["labels"])
            pilot = record["calibration"]
            self.assertEqual(set(pilot), {"linear", "slerp", *map(str, GRID)})
            columns = ("gain", "kl", "neutral_kl", "relative_norm", "gap")
            for row in pilot.values():
                x = self.samples(row, len(TASKS[task][-1]), columns)
                self.assertLess(abs(x[:, 0] - SHIFT).max(), 1e-4)
            reference = np.minimum(*[np.array(pilot[k]["by_prompt"]).mean(axis=0)[1:3]
                                     for k in ("linear", "slerp")])
            costs = np.array([np.array(pilot[str(w)]["by_prompt"]).mean(axis=0)[1:3] for w in GRID])
            self.assertEqual(record["mu"], GRID[np.argmax(1 - (costs / reference).max(axis=1))])
            arms = {"linear", "slerp", "geo", "masked", "cloud"}
            if record["mu"] != MU:
                arms.add("fixed")
            self.assertEqual(set(record["shift"]), arms)
            for name, row in record["shift"].items():
                x = self.samples(row, record["n"], columns)
                self.assertTrue(np.all(x[:, 1:] >= 0))
                self.assertAlmostEqual(row["max_error"], abs(x[:, 0] - SHIFT).max(), places=9)
                self.assertLess(row["max_error"], 1e-4)
                if name in original[task]["shift"]:
                    np.testing.assert_allclose(x[:, :4], original[task]["shift"][name]["by_prompt"],
                                               rtol=1e-8, atol=1e-12)

    def test_companion_tables(self):
        report = (HERE / "CLOUD.md").read_text()
        for body in tables():
            self.assertIn(body, report)


if __name__ == "__main__":
    unittest.main()
