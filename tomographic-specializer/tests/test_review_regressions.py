"""Offline checks for the review fixes; no downloaded checkpoints required."""
import copy
import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import deterministic_auditor as audit
import tomographic_specializer_engine as engine
import whitebox_specializer_transfer as transfer


class ReviewRegressions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as directory:
            cls.report = engine.run_self_test(directory)

    def run_audit(self, mutate=None, *, rehash=True):
        report = copy.deepcopy(self.report)
        if mutate is not None:
            mutate(report)
            if rehash:
                del report["output_sha256"]
                report["output_sha256"] = audit.canonical_sha256(report)
        with tempfile.TemporaryDirectory() as directory:
            infile = Path(directory) / "report.json"
            infile.write_text(json.dumps(report))
            result = audit.run_auditor(str(infile), directory, mutation_test=True)
            emitted = (Path(directory) / "INKLING2_SPECIALIZATION_BLUEPRINT.json").exists()
        return result, emitted

    def test_clean_audit_and_digest(self):
        result, emitted = self.run_audit()
        self.assertTrue(result["all_gates_passed"])
        self.assertTrue(emitted)
        self.assertTrue(result["mutation_tests"]["1d_rank_fake"]["caught_by_g2"])
        self.assertTrue(result["mutation_tests"]["non_replicating_claim"]["caught_by_g4"])
        digest = result.pop("audit_sha256")
        self.assertEqual(digest, audit.canonical_sha256(result))

    def test_corruption_blocks_blueprint(self):
        result, emitted = self.run_audit(lambda r: r.update(seed=123), rehash=False)
        self.assertFalse(result["gates"]["G3_RECEIPT_INTEGRITY"]["passed"])
        self.assertFalse(result["all_gates_passed"])
        self.assertFalse(emitted)

    def test_bad_token_counts_block_blueprint(self):
        def tamper(r):
            r["scan2_vocabulary_xray"]["embed_tokens"]["fold_token_counts"]["validation"] = 0
        result, emitted = self.run_audit(tamper)
        self.assertFalse(result["gates"]["G1_DISJOINTNESS"]["passed"])
        self.assertFalse(emitted)

    def test_failed_validation_blocks_synthesis(self):
        def tamper(r):
            r["scan4_llm_core"]["laws"]["Q>K>O>V_validation"]["holds"] = False
        result, emitted = self.run_audit(tamper)
        self.assertFalse(result["gates"]["G4_REPLICATION_GATE"]["passed"])
        self.assertFalse(result["all_gates_passed"])
        self.assertFalse(emitted)

    def test_invalid_weights_fail_g6(self):
        def tamper(r):
            r["scan4_llm_core"]["laws"]["Q>K>O>V_discovery"]["v_mean"] = -1
        result, emitted = self.run_audit(tamper)
        self.assertFalse(result["gates"]["G6_BLUEPRINT_SYNTHESIS"]["passed"])
        self.assertFalse(result["all_gates_passed"])
        self.assertFalse(emitted)

    def test_mxfp8_rejects_incomplete_rows(self):
        np.testing.assert_array_equal(
            engine.apply_block_scales(np.array([[1, 2, 3, 4]]), np.array([[2, 3]])),
            np.array([[2, 4, 9, 12]]))
        with self.assertRaises(engine.AuditError):
            engine.apply_block_scales(np.ones((2, 5)), np.ones((2, 2)))

    def test_legacy_depth_prior_is_applied(self):
        prior = {"early_layers": .3172, "late_layers": .1992, "ratio": 1.59}
        early, mid, late = [transfer.compute_depth_weight(prior, i, 24) for i in (0, 12, 23)]
        self.assertAlmostEqual(early, .3172 / .1992)
        self.assertGreater(early, mid)
        self.assertGreater(mid, late)
        self.assertEqual(late, 1)
        with self.assertRaises(RuntimeError):
            transfer.compute_depth_weight({"early_layer": .3}, 0, 24)

    def test_historical_tests_do_not_survive_holm(self):
        path = ROOT / "results/historical/transfer_verdict_qwen25_05b_cpu.json"
        result = json.loads(path.read_text())
        self.assertEqual(result["max_new_tokens"], 0)
        paired = result["paired_tests"]
        for row in paired.values():
            row["mcnemar_numeric_em"] = None
        transfer.adjust_paired_tests(paired)
        adjusted = [r["wilcoxon"]["p_holm"] for r in paired.values()]
        self.assertAlmostEqual(min(adjusted), .08985, places=4)
        self.assertTrue(all(p > .05 for p in adjusted))
        self.assertEqual(transfer.law4_verdict(paired)[0], "NULL_NO_DIFFERENCE")
        self.assertEqual(transfer.holm_adjust([.04, .02, .02]), [.06, .06, .06])

    def test_no_generation_does_not_score_empty_predictions(self):
        with patch.object(transfer, "evaluate_answer_nll", return_value=[.5]), \
             patch.object(transfer, "generate_test_predictions", side_effect=AssertionError):
            result = transfer.evaluate_model_full(
                None, SimpleNamespace(eos_token_id=0), [], [],
                SimpleNamespace(eval_batch_size=1, max_new_tokens=0), "cpu")
        self.assertIsNone(result["test_exact_match_numeric"])
        self.assertIsNone(result["test_per_example_correct_numeric"])
        self.assertIsNone(result["test_predictions"])


if __name__ == "__main__":
    unittest.main()
