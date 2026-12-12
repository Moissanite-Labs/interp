#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Audit both cloud backends and time independent batched geodesics."""
from pathlib import Path
import sys
import timeit

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import numpy as np

import cloud_lattice as cloud
from records import encode


def triples(rng, n, d):
    def covariance(x):
        return x @ x.swapaxes(-1, -2)

    x = rng.normal(size=(3, n, d, d))
    spd = np.eye(d) + covariance(x) / d
    yield "random", spd
    # Stress large coordinate disparities while preserving relative heights.
    scale = np.geomspace(1e-3, 1e3, d)
    yield "anisotropic", scale[:, None] * spd * scale
    q = np.linalg.qr(x)[0]
    yield "rotated", covariance(q * np.geomspace(1e-3, 1, d))
    # Nested coordinate flags, with repeated levels in a shared frame.
    xi = rng.integers(-3, 4, size=(3, n, 1, d)) / 2
    yield "flags", covariance(q[0] * np.exp(xi))
    yield "anisotropic_flags", covariance(scale[:, None] * q[0] * np.exp(xi))


def audit(native, triples_, u):
    a, c, z = triples_
    join, meet = cloud.join_meet(a, c)
    c_join, c_meet = native.join_meet(a, c)
    va, vc = cloud.volume(a), cloud.volume(c)
    ig = cloud.geodesic(a, c, u)
    ic = native.geodesic(a, c, u)
    def relative(actual, reference):
        return (np.linalg.norm(actual-reference, axis=(-2, -1))
                / np.linalg.norm(reference, axis=(-2, -1))).max()

    result = {
        "max_condition": np.linalg.cond(triples_).max(),
        "max_relative_matrix_error": relative(ic, ig),
        "max_relative_join_error": relative(c_join, join),
        "max_relative_meet_error": relative(c_meet, meet),
    }
    for backend, mid, high, low in (("numpy", ig, join, meet), ("c11", ic, c_join, c_meet)):
        def metrics(x, y):
            if backend == "c11":
                return native.metrics(x, y)[1:]
            return cloud.gap(y, x), cloud.distance(x, y)

        g_ac, d_ac = metrics(a, c)
        g_cz, d_cz = metrics(c, z)
        g_az, d_az = metrics(a, z)
        d_iz = metrics(mid, z)[1]
        upper = (1-u)*d_az**2 + u*d_cz**2 - u*(1-u)*d_ac**2
        vj, vm = cloud.volume(high), cloud.volume(low)
        result[backend] = {
            "max_valuation_error": abs(va + vc - vj - vm).max(),
            "max_gap_volume_error": abs(g_ac - vj + va).max(),
            "max_cat_violation": np.maximum(0, d_iz**2 - upper).max(),
            "max_directed_violation": np.maximum(0, g_az - g_ac - g_cz).max(),
            "max_affine_error": abs(cloud.volume(mid) - (1-u)*va - u*vc).max(),
        }
    return result


def benchmark():
    native = cloud.NativeCloud()
    seed, count, batch = 1701, 256, 2048
    rng = np.random.default_rng(seed)
    results = dict(seed=seed, triples_per_family=count, audit_dimension=6, batch=batch,
                   checks={}, geodesics_per_second={})
    for family, matrices in triples(rng, count, 6):
        results["checks"][family] = {
            "midpoint": audit(native, matrices, 0.5),
            "uniform": audit(native, matrices, rng.random(count)),
        }
    for d in (2, 6):
        a, c, _ = next(triples(rng, batch, d))[1]
        u = rng.random(batch)

        def rate(fn):
            fn(a, c, u)
            seconds = timeit.repeat(lambda: fn(a, c, u), number=5, repeat=5)
            return batch * 5 / np.median(seconds)

        results["geodesics_per_second"][str(d)] = dict(c11=rate(native.geodesic),
                                                       numpy=rate(cloud.geodesic))
    return results


if __name__ == "__main__":
    print(encode(benchmark()), end="")
