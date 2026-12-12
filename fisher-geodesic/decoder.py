# SPDX-License-Identifier: MIT
"""CPU Llama decoder with forward directional derivatives at the final position.

Only the fixed checkpoint below is supported. A batch carries the value, r JVPs
and optionally r(r+1)/2 mixed second derivatives through each matrix multiply.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import itertools
import json
from pathlib import Path
import struct

import numpy as np


REVISION = "93efa2f097d58c2a74874c7e644dbc9b0cee75a2"
DIGESTS = {
    "config.json": "1d556eab73b69c7f11f64c557a2f9c6f440bd4c6b89bb2584a6b498c92603843",
    "tokenizer.json": "9ca9acddb6525a194ec8ac7a87f24fbba7232a9a15ffa1af0c1224fcd888e47c",
    "model.safetensors": "80521b40281d6ce74e35c9282c22539e75aa0ac8578892b2a59955ef78d55da1",
}


def load_checkpoint(directory: Path):
    from tokenizers import Tokenizer

    for name, digest in DIGESTS.items():
        with (directory / name).open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise ValueError(f"Unexpected {name} for revision {REVISION}")
    cfg = json.loads((directory / "config.json").read_text())
    tokenizer = Tokenizer.from_file(str(directory / "tokenizer.json"))
    weights = {}
    # Expand BF16 one tensor at a time. Never retain a second full checkpoint.
    with (directory / "model.safetensors").open("rb") as f:
        size, = struct.unpack("<Q", f.read(8))
        header = json.loads(f.read(size))
        header.pop("__metadata__", None)
        for key, item in header.items():
            start, end = item["data_offsets"]
            if item["dtype"] != "BF16":
                raise ValueError(key)
            f.seek(8 + size + start)
            raw = np.fromfile(f, dtype="<u2", count=(end - start) // 2)
            weights[key] = np.left_shift(raw, 16, dtype=np.uint32).view(np.float32).reshape(item["shape"])
    return Decoder(cfg, weights), tokenizer


def linear(x, w):
    return (x.reshape(-1, x.shape[-1]) @ w.T).reshape(*x.shape[:-1], len(w))


def softmax(x):
    y = np.exp(x - x.max(axis=-1, keepdims=True))
    return y / y.sum(axis=-1, keepdims=True)


class Jets:
    """Chain and product rules on arrays shaped [batch, component, ...]."""

    def __init__(self, rank, second):
        self.rank = rank
        self.pairs = list(itertools.combinations_with_replacement(range(1, rank + 1), 2)) if second else []

    def seed(self, h, basis):
        x = np.zeros((len(h), 1 + self.rank + len(self.pairs), h.shape[-1]), dtype=h.dtype)
        x[:, 0] = h
        if self.rank:
            x[:, 1:1 + self.rank] = basis
        return x

    def mul(self, a, b):
        y = a * b[:, :1]
        y[:, 1:] += a[:, :1] * b[:, 1:]
        for k, (i, j) in enumerate(self.pairs, 1 + self.rank):
            y[:, k] += a[:, i] * b[:, j] + a[:, j] * b[:, i]
        return y

    def power(self, x, exponent):
        a = x[:, :1]
        value = a ** exponent
        slope = exponent * value / a
        y = slope * x
        y[:, :1] = value
        for k, (i, j) in enumerate(self.pairs, 1 + self.rank):
            y[:, k] += (exponent - 1) * slope[:, 0] / a[:, 0] * x[:, i] * x[:, j]
        return y

    def exp(self, x):
        value = np.exp(x[:, :1])
        y = np.empty_like(x)
        y[:, 1:] = x[:, 1:] * value
        y[:, :1] = value
        for k, (i, j) in enumerate(self.pairs, 1 + self.rank):
            y[:, k] += value[:, 0] * x[:, i] * x[:, j]
        return y

    def norm(self, x, w, eps):
        scale = self.mul(x, x).mean(axis=-1, keepdims=True)
        scale[:, 0] += eps
        return self.mul(x, self.power(scale, -0.5)) * w

    def silu(self, x):
        denom = self.exp(-x)
        denom[:, 0] += 1
        return self.mul(x, self.power(denom, -1))


@dataclass
class Context:
    states: dict[int, np.ndarray]
    cache: dict[int, tuple[np.ndarray, np.ndarray]]
    last: np.ndarray


class Decoder:
    def __init__(self, cfg, weights):
        self.layers = cfg["num_hidden_layers"]
        self.heads = cfg["num_attention_heads"]
        self.kv = cfg["num_key_value_heads"]
        self.width = cfg["hidden_size"] // self.heads
        self.eps = cfg["rms_norm_eps"]
        self.embedding = weights["model.embed_tokens.weight"]
        self.final = weights["model.norm.weight"]
        self.blocks = []
        for i in range(self.layers):
            self.blocks.append(tuple(weights[f"model.layers.{i}.{s}.weight"] for s in (
                "input_layernorm", "self_attn.q_proj", "self_attn.k_proj", "self_attn.v_proj",
                "self_attn.o_proj", "post_attention_layernorm", "mlp.gate_proj",
                "mlp.up_proj", "mlp.down_proj",
            )))
        freq = cfg["rope_theta"] ** (-np.arange(0, self.width, 2) / self.width)
        self.freq = np.tile(freq, 2).astype(self.embedding.dtype)

    def rotate(self, x, pos):
        phase = pos[..., None, None] * self.freq
        phase = phase.astype(x.dtype)
        a, b = np.split(x, 2, axis=-1)
        return x * np.cos(phase) + np.concatenate((-b, a), axis=-1) * np.sin(phase)

    def encode(self, sequences, layers):
        """Right padding never influences a valid position under causal attention."""
        n = len(sequences)
        last = np.array(list(map(len, sequences))) - 1
        if np.any(last < 0):
            raise ValueError("An empty prompt has no final state")
        steps = last.max() + 1
        ids = np.zeros((n, steps), dtype=int)
        for row, seq in zip(ids, sequences):
            row[:len(seq)] = seq
        h = self.embedding[ids]
        states, cache = {}, {}
        pos = np.arange(steps)
        mask = np.triu(np.full((steps, steps), -np.inf, h.dtype), 1)
        group = self.heads // self.kv

        def rms(x, w):
            return x * ((x * x).mean(axis=-1, keepdims=True) + self.eps) ** -0.5 * w

        for i, (a, q, k, v, o, b, gate, up, down) in enumerate(self.blocks):
            x = rms(h, a)
            query = self.rotate(linear(x, q).reshape(n, steps, -1, self.width), pos)
            key = self.rotate(linear(x, k).reshape(n, steps, -1, self.width), pos)
            value = linear(x, v).reshape(n, steps, -1, self.width)
            if i > min(layers):
                cache[i] = key, value
            scores = query.swapaxes(1, 2) @ key.repeat(group, 2).transpose(0, 2, 3, 1)
            attn = softmax(scores / self.width**0.5 + mask)
            out = attn @ value.repeat(group, 2).swapaxes(1, 2)
            h += linear(out.swapaxes(1, 2).reshape(h.shape), o)
            x = rms(h, b)
            g = linear(x, gate)
            h += linear((g / (1 + np.exp(-g))) * linear(x, up), down)
            if i in layers:
                states[i] = h[np.arange(n), last]
        return Context(states, cache, last)

    def suffix(self, ctx, layer, rows, h, basis=None, second=False, readout=None):
        """Replace the final state after zero-based block layer. Recompute its own K,V."""
        h = np.asarray(h, dtype=self.embedding.dtype)
        jet = Jets(0 if basis is None else basis.shape[1], second)
        h = jet.seed(h, basis)
        n, components = h.shape[:2]
        group = self.heads // self.kv
        pos = ctx.last[rows]
        for i in range(layer + 1, self.layers):
            a, q, k, v, o, b, gate, up, down = self.blocks[i]
            x = jet.norm(h, a, self.eps)
            query = self.rotate(linear(x, q).reshape(n, components, -1, self.width), pos[:, None])
            query = query.reshape(n, components, self.kv, group, self.width)
            key = self.rotate(linear(x, k).reshape(n, components, -1, self.width), pos[:, None])
            value = linear(x, v).reshape(key.shape)
            pk, pv = ctx.cache[i]
            prefix = np.einsum("nckgd,ntkd->nckgt", query, pk[rows])
            current = jet.mul(query, key[:, :, :, None]).sum(axis=-1, keepdims=True)
            scores = np.concatenate([prefix, current], axis=-1) / self.width**0.5
            invalid = np.arange(pk.shape[1])[None, :] >= pos[:, None]
            np.copyto(scores[:, 0, ..., :-1], -np.inf, where=invalid[:, None, None, :])
            scores[:, 0] -= scores[:, 0].max(axis=-1, keepdims=True)
            attn = jet.exp(scores)
            attn = jet.mul(attn, jet.power(attn.sum(axis=-1, keepdims=True), -1))
            out = np.einsum("nckgt,ntkd->nckgd", attn[..., :-1], pv[rows])
            out += jet.mul(attn[..., -1:], value[:, :, :, None])
            h += linear(out.reshape(h.shape), o)
            x = jet.norm(h, b, self.eps)
            h += linear(jet.mul(jet.silu(linear(x, gate)), linear(x, up)), down)
        return linear(jet.norm(h, self.final, self.eps), self.embedding if readout is None else readout)
