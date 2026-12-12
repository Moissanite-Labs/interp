# SPDX-License-Identifier: MIT
"""Independent NumPy reference and optional CPU throughput measurement."""

import json
from pathlib import Path
import sys
import tempfile
import timeit
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from native import Native


def edges(x, W, bias, ridge):
    """Return edge metrics, energies, and gradients for all left/right endpoints."""
    delta = np.diff(x, axis=0)
    z = ((x[:-1] + x[1:]) * 0.5) @ W.T + bias
    p = np.exp(z - z.max(axis=1, keepdims=True))
    p /= p.sum(axis=1, keepdims=True)
    jac = p[:, :, None] * (W - (p @ W)[:, None])
    G = W.T @ jac + ridge * np.eye(W.shape[1])
    flux = np.einsum("eij,ej->ei", G, delta)
    dz = delta @ W.T
    centered = dz - (p * dz).sum(axis=1, keepdims=True)
    correction = np.einsum("eki,ek->ei", jac, centered**2) / 4
    return G, (flux * delta).sum() / 2, correction - flux, correction + flux


def reference_path(initial, metric, steps):
    """Use batched NumPy solves and eliminate the unknown initial momentum."""
    x = initial.copy()
    G, energy, left, right = edges(x, *metric)
    for _ in range(steps):
        grad = right[:-1] + left[1:]
        prefix = np.vstack([np.zeros(x.shape[1]), np.cumsum(grad, axis=0)])
        inv = np.linalg.inv(G)
        p0 = np.linalg.solve(inv.sum(axis=0), -np.einsum("eij,ej->i", inv, prefix))
        u = np.einsum("eij,ej->ei", inv, prefix + p0).cumsum(axis=0)[:-1]
        slope = (u * grad).sum()
        if slope >= -1e-23:
            break
        t = 1.0
        trial = x.copy()
        while t >= 1e-12:
            trial[1:-1] = x[1:-1] + t * u
            values = edges(trial, *metric)
            if values[1] <= energy + 1e-4 * t * slope + 8 * np.finfo(float).eps * energy:
                G, energy, left, right = values
                break
            t *= 0.5
        else:
            raise RuntimeError("reference line search failed")
        x = trial
    return x


def reference_ladder(path, displacement, metric):
    """Use finite-difference Newton solves for both ladder equations."""
    def stationary(x, m, y):
        _, _, left, right = edges(np.array([x, m, y]), *metric)
        return right[0] + left[1]

    def root(residual, x):
        for _ in range(12):
            r = residual(x)
            if np.max(np.abs(r)) < 1e-14:
                return x
            h = 1e-5 * np.eye(len(x))
            J = np.array([residual(x + e) - residual(x - e) for e in h]).T / 2e-5
            x = x - np.linalg.solve(J, r)
        raise RuntimeError("reference ladder failed to converge")

    v = displacement.copy()
    for a, b in zip(path[:-1], path[1:]):
        mid = root(lambda m: stationary(a + v, m, b), (a + v + b) / 2)
        tip = root(lambda y: stationary(a, mid, y), 2 * mid - a)
        v = tip - b
    return v


def fixture():
    rng = np.random.default_rng(1123)
    W = rng.normal(size=(16, 4))
    metric = W, rng.normal(size=16), 0.15
    path = np.linspace([-1.1, 0.4, 0, 0.8], [0.8, -0.2, 0.5, 0.2], 9)
    loop = np.array([[0, 0, 0, 0], [0.12, 0, 0, 0], [0.12, 0.1, 0, 0],
                     [0, 0.1, 0, 0], [0, 0, 0, 0]], dtype=float)
    return path, metric, loop, np.array([0.02, 0, 0, 0])


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as tmp:
            cls.kernel = Native(Path(tmp))

    def test_direction(self):
        rng = np.random.default_rng(78)
        for m, d in [(2, 1), (8, 4), (12, 3), (3, 32)]:
            J = rng.normal(size=(m, d, d))
            G = J.swapaxes(-1, -2) @ J + np.eye(d)
            grad = rng.normal(size=(m - 1, d))
            D = np.diff(np.eye(m + 1), axis=0)[:, 1:-1]
            H = np.einsum("ek,eij,el->kilj", D, G, D).reshape(grad.size, grad.size)
            expected = np.linalg.solve(H, -grad.ravel()).reshape(grad.shape)
            np.testing.assert_allclose(self.kernel.direction(G, grad), expected, atol=1e-11, rtol=0)

    def test_fisher(self):
        path, metric, loop, v = fixture()
        original = path.copy()
        actual = self.kernel.relax(path, *metric, steps=6)
        np.testing.assert_array_equal(original, path)
        np.testing.assert_array_equal(actual[[0, -1]], path[[0, -1]])
        self.assertLess(edges(actual, *metric)[1], edges(path, *metric)[1])
        expected = reference_path(path, metric, 6)
        np.testing.assert_allclose(actual, expected, atol=1e-11, rtol=0)
        stationary = self.kernel.relax(path, *metric, steps=20)
        _, _, left, right = edges(stationary, *metric)
        self.assertLess(np.max(np.abs(right[:-1] + left[1:])), 1e-11)
        np.testing.assert_allclose(stationary, reference_path(path, metric, 20), atol=1e-11, rtol=0)
        tip = self.kernel.ladder(loop, v, *metric)
        self.assertGreater(np.linalg.norm(tip - v), 1e-7)
        np.testing.assert_allclose(tip, reference_ladder(loop, v, metric), atol=1e-11, rtol=0)
        flat = self.kernel.ladder(loop, v, np.zeros((2, 4)), [0, 0], 0.1)
        np.testing.assert_allclose(flat, v, atol=1e-14, rtol=0)

    def test_small_loop_curvature(self):
        # Three-class Fisher geometry maps to a radius-two sphere via 2 sqrt(p).
        # Compare the angle with K * area to leading order about uniform p.
        metric = np.array([[1., 0.], [0., 1.], [0., 0.]]), np.zeros(3), 1e-10
        corners = np.array([[-1, -1], [1, -1], [1, 1], [-1, 1], [-1, -1]]) * 0.05
        sides = np.linspace(corners[:-1], corners[1:], 8, endpoint=False, axis=1)
        loop = np.vstack([sides.reshape(-1, 2), corners[-1]])
        v = np.array([1e-4, 0])
        tip = self.kernel.ladder(loop, v, *metric)
        G = edges(corners[[0, 0]], *metric)[0][0]
        angle = np.arctan2(np.sqrt(np.linalg.det(G)) * np.linalg.det([v, tip]), v @ G @ tip)
        expected = 0.25 * 0.1**2 / np.sqrt(27.0)
        self.assertAlmostEqual(angle, expected, delta=expected * 0.01)

    def test_invalid(self):
        for block in ([[1., 2.], [2., 1.]], [[1., 1.], [0., 1.]], [[np.nan]]):
            with self.assertRaises(ValueError):
                self.kernel.direction([block, block], np.ones((1, len(block))))
        with self.assertRaises(ValueError):
            self.kernel.direction(np.ones((3, 1, 1)), [[1.]])
        path, metric, loop, v = fixture()
        for steps in [-1, 0, 1.5]:
            with self.assertRaises(ValueError):
                self.kernel.relax(path, *metric, steps=steps)
        with self.assertRaises(ValueError):
            self.kernel.ladder(loop, v[:-1], *metric)


def benchmark():
    path, metric, loop, v = fixture()
    with tempfile.TemporaryDirectory() as tmp:
        kernel = Native(Path(tmp))

    def c_path():
        return kernel.relax(path, *metric, steps=6)

    def numpy_path():
        return reference_path(path, metric, 6)

    def rate(fn, count):
        return count / np.median(timeit.repeat(fn, number=count, repeat=5))

    return {
        "max_path_error": float(np.max(np.abs(c_path() - numpy_path()))),
        "max_ladder_error": float(np.max(np.abs(
            kernel.ladder(loop, v, *metric) - reference_ladder(loop, v, metric)))),
        "c11_paths_per_second": rate(c_path, 1000),
        "numpy_paths_per_second": rate(numpy_path, 100),
    }


if __name__ == "__main__":
    if sys.argv[1:] == ["--benchmark"]:
        print(json.dumps(benchmark(), sort_keys=True, indent=2, allow_nan=False))
    else:
        unittest.main()
