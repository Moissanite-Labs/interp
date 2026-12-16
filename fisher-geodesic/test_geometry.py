# SPDX-License-Identifier: MIT
"""Independent closed forms and finite differences for the small-chart solver."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from geometry import christoffel, energy_gradient, refine, relax, softmax_pullback, transport
from native import Native
from pullback import connection, fisher


def sphere(x):
    denom = 1 + np.sum(x * x, axis=1, keepdims=True)
    g = (4 / denom**2)[:, :, None] * np.eye(x.shape[1])
    return g, (-4 * x / denom)[:, :, None, None] * g[:, None]


def half_plane(x):
    y = x[:, 1]
    if np.any(y <= 0):
        raise ValueError("upper half-plane requires y > 0")
    g = np.eye(2) / y[:, None, None]**2
    return g, np.stack((np.zeros_like(g), -2 * g / y[:, None, None]), axis=1)


def lift(x):
    radius = np.sum(x * x, axis=-1, keepdims=True)
    return np.concatenate((2 * x, 1 - radius), axis=-1) / (1 + radius)


def great_circle(a, b, t):
    u, v = lift(a), lift(b)
    angle = np.arccos(u @ v)
    point = (np.sin((1 - t) * angle) * u + np.sin(t * angle) * v) / np.sin(angle)
    return point[:, :-1] / (1 + point[:, -1:])


def disk_center(a, b):
    # The Euclidean center of a hyperbolic geodesic lies on y = 0.
    return (b @ b - a @ a) / (2 * (b[0] - a[0]))


def hyperbolic_arc(a, b, t):
    c = disk_center(a, b)
    radius = np.hypot(a[0] - c, a[1])
    # On the circle, the line element is |d theta| / sin(theta).
    u = np.arcsinh((c - a[0]) / a[1])
    v = np.arcsinh((c - b[0]) / b[1])
    s = (1 - t) * u + t * v
    return np.hstack((c - radius * np.tanh(s), radius / np.cosh(s)))


def spherical_excess(vertices):
    a, b, c = lift(vertices)
    return 2 * np.arctan2(np.linalg.det([a, b, c]), 1 + a @ b + b @ c + c @ a)


def negative_area(vertices):
    def tangent(a, b):
        ray = np.array([a[1], disk_center(a, b) - a[0]])
        return ray * np.sign(b[0] - a[0]) / np.linalg.norm(ray)

    # Conformality makes the Euclidean angle between tangents intrinsic.
    angles = [np.arccos(tangent(a, vertices[i - 1]) @ tangent(a, vertices[(i + 1) % 3]))
              for i, a in enumerate(vertices)]
    return sum(angles) - np.pi


def check_triangle(metric, exact, vertices, expected, direction):
    loop = np.eye(2)
    error = 0.0
    for start, end in zip(vertices, np.roll(vertices, -1, axis=0)):
        path, matrix = refine(metric, start, end, direction=direction)
        oracle = exact(start, end, np.linspace(0, 1, len(path))[:, None])
        error = max(error, np.linalg.norm(path - oracle, axis=1).max())
        loop = matrix @ loop
    angle = np.arctan2(loop[1, 0], loop[0, 0])
    return dict(path=error, angle=angle, holonomy=abs(angle - expected(vertices)),
                isometry=np.linalg.norm(loop.T @ loop - np.eye(2)))


WEIGHTS = np.array([[1.4, -0.6, 0.8], [-0.2, 0.7, -0.7], [1.3, 1.7, 0.1],
                    [-2.1, -0.9, 0.25], [0.0, -0.6, 1.0]])
RIDGE = 0.08


def warp(points):
    x, y = points.T
    values = np.stack([x + 0.45 * y**2, y + 0.3 * x**2, x * y], axis=1)
    jac = np.ones((len(x), 3, 2))
    jac[:, 0, 1], jac[:, 1, 0] = 0.9 * y, 0.6 * x
    jac[:, 2, 0], jac[:, 2, 1] = y, x
    second = np.array([[[0, 0], [0, 0.9]], [[0.6, 0], [0, 0]], [[0, 1], [1, 0]]])
    return values, jac, np.broadcast_to(second, (len(x), 3, 2, 2))


def reference_metric(point):
    # Deliberately form the categorical covariance, independent of score moments.
    x, y = point
    z = WEIGHTS @ [x + 0.45 * y * y, y + 0.3 * x * x, x * y]
    jac = WEIGHTS @ [[1, 0.9 * y], [0.6 * x, 1], [y, x]]
    p = np.exp(z) / np.exp(z).sum()
    return jac.T @ (np.diag(p) - np.outer(p, p)) @ jac + RIDGE * np.eye(2)


def reference_energy(path):
    return sum((b - a) @ reference_metric((a + b) / 2) @ (b - a) / 2
               for a, b in zip(path[:-1], path[1:]))


def central_difference(f, x, step=1e-5):
    directions = np.eye(x.size).reshape((-1, *x.shape))
    return np.array([(f(x + step * e) - f(x - step * e)) / (2 * step)
                     for e in directions])


def reference_connection(x):
    dg = central_difference(reference_metric, x)
    inverse = np.linalg.inv(reference_metric(x))
    gamma = np.zeros((2, 2, 2))
    for i, j, k, l in np.ndindex(2, 2, 2, 2):
        gamma[i, j, k] += inverse[i, l] * (dg[j, k, l] + dg[k, j, l] - dg[l, j, k]) / 2
    return gamma


def check_softmax():
    metric = softmax_pullback(WEIGHTS, warp, RIDGE)
    a, b = np.array([-0.75, 0.28]), np.array([0.57, 1.12])
    line = np.linspace(a, b, 11)
    t = np.linspace(0, 1, len(line))[:, None]
    r, s = np.linalg.norm(a), np.linalg.norm(b)
    angle = np.arccos(a @ b / (r * s))
    arc = (np.sin((1 - t) * angle) * a / r + np.sin(t * angle) * b / s)
    arc *= ((1 - t) * r + t * s) / np.sin(angle)
    path = relax(metric, line)
    energy, residual = energy_gradient(metric, path)
    fd = central_difference(reference_energy, arc).reshape(arc.shape)
    connection = np.array([reference_connection(x) for x in arc])
    return dict(geo=energy, lerp=reference_energy(line), slerp=reference_energy(arc),
                energy=abs(energy - reference_energy(path)),
                residual=np.abs(residual).max(),
                gradient=np.abs(energy_gradient(metric, arc)[1] - fd[1:-1]).max(),
                christoffel=np.abs(christoffel(metric, arc) - connection).max())


class GeometryTests(unittest.TestCase):
    def test_closed_forms(self):
        triangles = [
            (sphere, great_circle, [[-0.4, -0.2], [0.43, -0.11], [0.08, 0.57]], spherical_excess),
            (half_plane, hyperbolic_arc, [[-0.7, 0.9], [0.62, 0.85], [0.14, 1.65]], negative_area),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            native = Native(Path(tmp))
            for metric, exact, vertices, expected in triangles:
                for name, direction in [("Newton", None), ("C11", native.direction)]:
                    with self.subTest(metric=metric.__name__, solver=name):
                        errors = check_triangle(metric, exact, np.array(vertices), expected, direction)
                        print(metric.__name__, name, json.dumps(errors, sort_keys=True))
                        for field in ("path", "holonomy", "isometry"):
                            self.assertLess(errors[field], 1e-10)
                        self.assertGreater(abs(errors["angle"]), 0.1)

    def test_high_dimension(self):
        a, b = np.array([[-0.2, 0.1, 0.3, -0.2], [0.1, 0.5, 0.2, 0.3]])
        path, matrix = refine(sphere, a, b)
        expected = great_circle(a, b, np.linspace(0, 1, len(path))[:, None])
        self.assertLess(np.linalg.norm(path - expected, axis=1).max(), 1e-10)
        g, _ = sphere(np.stack((a, b)))
        np.testing.assert_allclose(matrix.T @ g[1] @ matrix, g[0], atol=1e-10, rtol=0)

    def test_categorical_curvature(self):
        # Logits (x, y, 0) cover the positive octant of a radius-two sphere
        # under F = 2 sqrt(p). The Hessian of this logit map vanishes.
        jets = np.zeros((3, 6, 3))
        jets[:, 0, :2] = [[0, 0], [-1.4, 0.8], [1.1, -0.5]]
        jets[:, 1:3] = np.eye(3)[:2]
        g, lower, curvature = fisher(jets, 2, 0.0, curvature=True)
        np.testing.assert_allclose(curvature, 0.25, atol=1e-13, rtol=0)
        p = np.exp(jets[:, 0])
        p /= p.sum(axis=1, keepdims=True)
        # Use polar axis 0 and azimuth atan(exp(-y/2)). In the oriented
        # Gram-Schmidt frame the spin form is cos(polar) d(azimuth).
        omega = np.zeros((len(p), 2))
        omega[:, 1] = -0.5 * np.sqrt(p.prod(axis=1)) / (1 - p[:, 0])
        np.testing.assert_allclose(connection(g, lower), omega, atol=1e-13, rtol=0)

    def test_warped_softmax(self):
        errors = check_softmax()
        print("warped", json.dumps(errors, sort_keys=True))
        self.assertLess(errors["geo"], min(errors["lerp"], errors["slerp"]))
        for field in ("energy", "residual"):
            self.assertLess(errors[field], 1e-11)
        for field in ("gradient", "christoffel"):
            self.assertLess(errors[field], 1e-7)

    def test_transport_inverse_and_rejections(self):
        line = np.linspace([0.1, 0.7], [1.1, 0.3], 8)
        product = transport(half_plane, line[::-1]) @ transport(half_plane, line)
        np.testing.assert_allclose(product, np.eye(2), atol=1e-13, rtol=0)
        with self.assertRaises(ValueError):
            relax(half_plane, -line)
        with self.assertRaises(ValueError):
            energy_gradient(sphere, line[:1])
        with self.assertRaises(ArithmeticError):
            relax(sphere, line, iterations=0)


if __name__ == "__main__":
    unittest.main()
