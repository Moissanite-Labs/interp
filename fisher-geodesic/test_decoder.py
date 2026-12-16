# SPDX-License-Identifier: MIT
"""Small float64 grouped-query Transformer, built entirely offline."""
from pathlib import Path
import sys
import tempfile
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from decoder import Decoder
from native import Native
from paths import audit_layer, baselines
from pullback import action, Chart, frame, loops
from prompts import PAIRS, TASKS, NEUTRAL
from holdout import HOLDOUT


def tiny_model():
    rng = np.random.default_rng(732)
    d, hidden = 16, 30
    cfg = dict(num_hidden_layers=3, hidden_size=d, num_attention_heads=4, num_key_value_heads=2,
               rope_theta=10000, rms_norm_eps=1e-5)
    weights = {"model.embed_tokens.weight": rng.normal(size=(41, d)) * 0.2,
               "model.norm.weight": rng.uniform(0.5, 1.5, d)}
    for i in range(3):
        for name, shape in {
            "input_layernorm": (d,), "post_attention_layernorm": (d,),
            "self_attn.q_proj": (d, d), "self_attn.k_proj": (8, d),
            "self_attn.v_proj": (8, d), "self_attn.o_proj": (d, d),
            "mlp.up_proj": (hidden, d), "mlp.gate_proj": (hidden, d), "mlp.down_proj": (d, hidden),
        }.items():
            w = rng.uniform(0.5, 1.5, d) if len(shape) == 1 else rng.normal(size=shape) * 0.14
            weights[f"model.layers.{i}.{name}.weight"] = w
    return Decoder(cfg, weights)


class DecoderTests(unittest.TestCase):
    def setUp(self):
        self.model = tiny_model()
        self.ctx = self.model.encode([[2, 4, 8], [5], [6, 7], [1, 4, 3, 2]], [0, 1, 2])
        a, b = np.split(self.ctx.states[0], 2)
        self.chart = Chart(self.model, self.ctx, 0, frame([b - a, a]))

    def test_replay_and_jets(self):
        rows = np.arange(2)
        last = self.ctx.states[2][:2]
        logits = last / np.sqrt((last**2).mean(axis=1, keepdims=True) + self.model.eps)
        expected = (logits * self.model.final) @ self.model.embedding.T
        x = np.zeros((2, 2))
        z = self.chart.evaluate(rows, x, 2)
        np.testing.assert_allclose(z[:, 0], expected, atol=1e-13)
        for j in range(2):
            step = 2e-6
            v = np.eye(2)[j] * step
            diff = (self.chart.evaluate(rows, x + v, 1) - self.chart.evaluate(rows, x - v, 1)) / (2 * step)
            np.testing.assert_allclose(diff, z[:, [1+j, 3+j, 4+j]], rtol=2e-7, atol=3e-8)

    def test_variation_and_connection(self):
        x, _ = baselines(self.chart, self.ctx.states[0][2:], 8)
        grad = action(self.chart, x)[3]
        u = np.random.default_rng(7).normal(size=x.shape)
        u[:, [0, -1]] = 0
        eps = 1e-6
        diff = (action(self.chart, x + eps*u)[0] - action(self.chart, x - eps*u)[0]) / (2*eps)
        np.testing.assert_allclose(diff, (grad * u[:, 1:-1]).sum(axis=(1, 2)), atol=1e-7)
        loop = loops(self.chart, 1e-4)
        np.testing.assert_allclose(loop["K"], loop["half_density"], atol=1e-6)

    def test_panel(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = audit_layer(self.model, self.ctx, 0, Native(Path(tmp)),
                                 np.array([[1, 3], [2, 4]]), np.eye(16)[:2])
        for arm in ("lerp", "slerp"):
            self.assertLess(report["geo"]["energy"], report[arm]["energy"])
        self.assertGreater(report["geo"]["js_mean"], 0)

    def test_holdout(self):
        texts = [s for pair in PAIRS for s in pair[1:3]]
        self.assertEqual(len(texts), 48)
        self.assertEqual(len(set(row[0] for row in PAIRS)), 4)
        self.assertEqual(len(TASKS), 3)
        self.assertEqual(set(TASKS), set(HOLDOUT))
        for name, (a, b, train, calibration) in TASKS.items():
            self.assertEqual((len(train), len(calibration), len(HOLDOUT[name])), (8, 24, 24))
            self.assertFalse({a, b}.intersection(NEUTRAL))
            texts.extend([s for pair in train for s in pair] + calibration + HOLDOUT[name])
        self.assertEqual(len(set(texts)), len(texts))


if __name__ == "__main__":
    unittest.main()
