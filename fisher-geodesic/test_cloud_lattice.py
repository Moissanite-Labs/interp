# SPDX-License-Identifier: MIT
"""Analytic heights, coordinate changes and finite precision CAT checks."""
from pathlib import Path
import sys
import unittest

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cloud_lattice as cloud
from bench_cloud import audit, triples


class CloudTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.native = cloud.NativeCloud()

    def test_tail_and_orientation(self):
        xi = np.array([-1., 0, 0.25, 1.5])
        a = np.diag([1., 2., 3., 4.])
        c = a * np.exp(2*xi)
        s = np.linspace(-2, 2, 33)
        expected = np.maximum(xi - s[:, None], 0).mean(axis=-1)
        np.testing.assert_allclose(cloud.heights(a, c), xi[::-1], atol=1e-15)
        np.testing.assert_allclose(cloud.tail(a, c, s), expected, atol=1e-15)
        self.assertAlmostEqual(cloud.gap(c, a), 1.75)
        self.assertAlmostEqual(cloud.gap(a, c), 1.)
        self.assertAlmostEqual(cloud.distance(c, a), np.linalg.norm(xi))
        tail, gap, dist = self.native.metrics(a, c, s)
        np.testing.assert_allclose(tail, expected, atol=1e-15)
        np.testing.assert_allclose(gap, 1.75)
        np.testing.assert_allclose(dist, np.linalg.norm(xi))

    def test_congruence_and_constant_speed(self):
        # Both matrices need the same change of coordinates, which need
        # not be orthogonal. The expected segment is explicit in that frame.
        rng = np.random.default_rng(41)
        t = rng.normal(size=(7, 4, 4)) + 5*np.eye(4)
        x = rng.uniform(-1, 1, size=(7, 4))

        def lift(heights):
            return (t * np.exp(2*heights)[..., None, :]) @ t.swapaxes(-1, -2)

        a, c = lift(np.zeros_like(x)), lift(x)
        for envelopes in (cloud.join_meet, self.native.join_meet):
            join, meet = envelopes(a, c)
            np.testing.assert_allclose(join, lift(np.maximum(0, x)), atol=1e-12)
            np.testing.assert_allclose(meet, lift(np.minimum(0, x)), atol=1e-12)
        u = np.linspace(0, 1, 9)[:, None]
        for segment in (cloud.geodesic, self.native.geodesic):
            path = segment(a, c, u)
            np.testing.assert_array_equal(path[0], a)
            np.testing.assert_array_equal(path[-1], c)
            np.testing.assert_allclose(path, lift(x*u[..., None]), atol=1e-12, rtol=1e-13)
            np.testing.assert_allclose(cloud.distance(a, path), u*np.linalg.norm(x, axis=-1),
                                       atol=1e-13, rtol=0)

    def test_convexity_and_valuation(self):
        rng = np.random.default_rng(520)
        for family, abc in triples(rng, 64, 4):
            for u in (0.5, rng.random(64)):
                with self.subTest(family=family):
                    result = audit(self.native, abc, u)
                    # Independently rotated condition-1e6 covariances
                    # incur cancellation in logdet and reconstruction.
                    tol = 2e-9 if family == "rotated" else 1e-13
                    self.assertLess(result["max_relative_matrix_error"], tol)
                    self.assertLess(result["max_relative_join_error"], tol)
                    self.assertLess(result["max_relative_meet_error"], tol)
                    for mode in ("numpy", "c11"):
                        self.assertLess(result[mode]["max_valuation_error"], tol)
                        self.assertLess(result[mode]["max_gap_volume_error"], tol)
                        self.assertLess(result[mode]["max_affine_error"], tol)
                        self.assertLess(result[mode]["max_cat_violation"], 1e-13)
                        self.assertLess(result[mode]["max_directed_violation"], 1e-13)

    def test_dimensions(self):
        rng = np.random.default_rng(255)
        for d in (1, 2, 6, 32):
            a, c, _ = next(triples(rng, 4, d))[1]
            mid = self.native.geodesic(a, c, 0.5)
            # Characteristic equation for the geometric mean.
            np.testing.assert_allclose(mid @ np.linalg.solve(a, mid), c, atol=1e-13, rtol=1e-13)
            result = self.native.metrics(a, c, 0.1)
            expected = cloud.tail(a, c, 0.1), cloud.gap(c, a), cloud.distance(a, c)
            np.testing.assert_allclose(result, expected, atol=1e-13, rtol=1e-13)
            join, meet = self.native.join_meet(a[:, None], c)
            np.testing.assert_allclose(join + meet, a[:, None] + c, atol=1e-13, rtol=1e-13)

    def test_invalid(self):
        for segment in (cloud.geodesic, self.native.geodesic):
            for a in (np.eye(1), np.eye(0), np.zeros((2, 2)), np.empty((2, 1)), np.diag([1., -1.]),
                      [[1, 2], [1, 1]], np.diag([np.nan, 1.])):
                with self.assertRaises(ValueError):
                    segment(a, np.eye(2), 0.5)
            for t in (np.nan, np.inf, -1, 1.1):
                with self.assertRaises(ValueError):
                    segment(np.eye(2), np.eye(2), t)
        with self.assertRaises(ValueError):
            self.native.metrics(np.eye(33), np.eye(33))
        with self.assertRaises(ValueError):
            self.native.join_meet(np.eye(2), np.zeros((2, 2)))
        with self.assertRaises(ValueError):
            cloud.tail(np.eye(2), np.eye(2), np.nan)


if __name__ == "__main__":
    unittest.main()
