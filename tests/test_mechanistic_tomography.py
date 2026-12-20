#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Offline numerical identities for the mechanistic tomography operators."""
import ast
from pathlib import Path
import sys
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from mechanistic_tomography import fingerprint_tomography as ft
from mechanistic_tomography import swiglu_damper as sd


class TomographyTests(unittest.TestCase):
    def setUp(self):
        self.rng = np.random.default_rng(731)

    def test_swiglu_derivative(self):
        for scale in (0.2, 1, 3):
            u, a = self.rng.normal(size=(2, 5))
            wg, wu = self.rng.normal(size=(2, 8, 5))*scale
            wd = self.rng.normal(size=(4, 8))
            v, g = sd.jacobian_split(u, a, wg, wu, wd)
            self.assertLess(np.max(np.abs(v+g-sd.finite_difference(u, a, wg, wu, wd))), 1e-6)
        with self.assertRaises(ValueError):
            sd.finite_difference(u, a, wg, wu, wd, 0)
        with self.assertRaises(ValueError):
            sd.jacobian_split(u, a[:-1], wg, wu, wd)

    def test_reactive_projection_and_controls(self):
        x, a, z = self.rng.normal(size=(3, 8))
        for sign in (-0.4, 0.4):
            result = sd.reactive_response(x, a, lambda v: sign*v, z)
            self.assertAlmostEqual(result['gain'], sign)
            self.assertAlmostEqual((result['response']-result['q']) @ a, max(sign, 0)*(a@a))
            np.testing.assert_allclose(result['cancel_off'], result['h']-result['q'])
            np.testing.assert_allclose(result['no_response'], result['y']+result['b'])
            self.assertAlmostEqual(np.linalg.norm(result['control']), np.linalg.norm(result['q']))
            self.assertAlmostEqual(result['control']@a, 0, places=12)
            self.assertAlmostEqual(result['control']@x, 0, places=12)
        with self.assertRaises(ValueError):
            sd.reactive_response(x, np.zeros_like(a), lambda v: v, z)
        with self.assertRaises(ValueError):
            sd.reactive_response(x, a, lambda v: -v, a)

    def test_pillars(self):
        x = self.rng.normal(size=(20, 8))
        p, tail = ft.pillar_split(x, 3)
        np.testing.assert_allclose(p+tail, x, atol=1e-12)
        np.testing.assert_allclose(p.T@tail, np.zeros((8, 8)), atol=1e-12)
        self.assertEqual(np.linalg.matrix_rank(p), 3)
        with self.assertRaises(ValueError):
            ft.pillar_split(x, 9)

    def test_cka_neighbors(self):
        a = self.rng.normal(size=(20, 6))
        q, _ = np.linalg.qr(self.rng.normal(size=(6, 6)))
        self.assertAlmostEqual(ft.linear_cka(a, 7*a@q+3), 1)
        self.assertAlmostEqual(ft.linear_cka(a, a@q), ft.linear_cka(a@q, a))
        self.assertEqual(ft.mutual_knn(a, a@q, 4), 1)
        self.assertAlmostEqual(ft.mutual_knn(a, a+1, 3), ft.mutual_knn(a+1, a, 3))
        with self.assertRaises(ValueError):
            ft.linear_cka(np.ones((3, 2)), a[:3])
        with self.assertRaises(ValueError):
            ft.mutual_knn(np.zeros((3, 2)), np.ones((3, 2)), 1)
        with self.assertRaises(ValueError):
            ft.mutual_knn(a, a, 20)

    def test_procrustes_bound(self):
        x = self.rng.normal(size=(12, 5))
        q, _ = np.linalg.qr(self.rng.normal(size=(5, 5)))
        self.assertAlmostEqual(ft.procrustes_r2(x, 3*x@q+2), 1)
        self.assertAlmostEqual(ft.procrustes_r2(x, x[:, :1]), ft.procrustes_r2(x[:, :1], x))
        u, _, _ = np.linalg.svd(x-x.mean(0), full_matrices=False)
        self.assertAlmostEqual(ft.procrustes_r2(x, u[:, :1]), ft.rank1_upper_bound(x))
        for _ in range(10):
            self.assertLessEqual(ft.procrustes_r2(x, self.rng.normal(size=(12, 1))), ft.rank1_upper_bound(x)+1e-12)
        with self.assertRaises(ValueError):
            ft.procrustes_r2(x, np.ones((12, 1)))

    def test_graph_spectrum_and_wrap(self):
        for n in (5, 7, 10, 12, 32):
            for kind in ('P3', 'C2', 'C3'):
                b, eig = ft.graph_template(n, kind)
                self.assertLess(ft.eigen_residual(b, eig, cycle=kind != 'P3'), 1e-13)
                self.assertAlmostEqual(np.linalg.norm(b), 1)
                self.assertGreater(ft.wrap_ratio(b), 0)
        b, _ = ft.graph_template(10, 'C2')
        self.assertAlmostEqual(ft.wrap_ratio(b), 0.30901699437494745)
        with self.assertRaises(ValueError):
            ft.graph_template(4, 'P3')
        with self.assertRaises(ValueError):
            ft.wrap_ratio(np.ones((5, 3)))

    def test_permutation_pvalue(self):
        null = np.array([0., 1., 1., 2.])
        self.assertEqual(ft.permutation_pvalue(1, null), 4/5)
        self.assertEqual(ft.permutation_pvalue(3, null), 1/5)
        self.assertGreaterEqual(ft.permutation_pvalue(0, null), ft.permutation_pvalue(1, null))
        with self.assertRaises(ValueError):
            ft.permutation_pvalue(0, [])

    def test_no_bare_asserts(self):
        for path in (ROOT/'mechanistic_tomography').glob('*.py'):
            self.assertFalse(any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_text()))))
        self.assertFalse(any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_text()))))


if __name__ == '__main__':
    unittest.main()
