# SPDX-License-Identifier: MIT
"""ctypes bindings for the small-dimensional C11 midpoint solver."""

import ctypes as ct
from pathlib import Path
import subprocess
import tempfile

import numpy as np


SOURCE = Path(__file__).resolve().with_name("csrc") / "geodesic_relax.c"
FLAGS = ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic"]
_Ptr = ct.POINTER(ct.c_double)
_Size = ct.c_size_t
_Array = np.ctypeslib.ndpointer(np.float64, flags=("C_CONTIGUOUS", "ALIGNED"))


class _Fisher(ct.Structure):
    _fields_ = [("d", _Size), ("k", _Size), ("W", _Ptr), ("bias", _Ptr), ("ridge", ct.c_double)]


def _array(value, ndim):
    a = np.require(value, dtype=np.float64, requirements=["C", "A"])
    if a.ndim != ndim or not a.size or not np.isfinite(a).all():
        raise ValueError(f"expected a nonempty finite array of rank {ndim}")
    return a


def _metric(d, W, bias, ridge):
    W = _array(W, 2)
    bias = _array(bias, 1)
    if W.shape != (bias.size, d) or not np.isfinite(ridge) or ridge <= 0:
        raise ValueError("expected (vocabulary, dimension) weights, matching bias and positive ridge")
    f = _Fisher(d, bias.size, W.ctypes.data_as(_Ptr), bias.ctypes.data_as(_Ptr), ridge)
    # Hold both NumPy owners across the foreign call, even for converted inputs.
    f.owners = W, bias
    return f


class Native:
    """Build in a private temporary directory. Dimensions 1 through 32."""

    def __init__(self, directory: Path):
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            lib = Path(tmp).resolve() / "geodesic_relax.so"
            subprocess.run(["cc", *FLAGS, "-fPIC", "-shared", str(SOURCE), "-lm", "-o", str(lib)],
                           check=True)
            self.lib = ct.CDLL(str(lib))
        self.lib.direction.argtypes = [_Size, _Size, _Array, _Array, _Array]
        self.lib.relax.argtypes = [ct.POINTER(_Fisher), _Size, _Array, _Size]
        self.lib.ladder.argtypes = [ct.POINTER(_Fisher), _Size, _Array, _Array]
        self.lib.direction.restype = self.lib.relax.restype = self.lib.ladder.restype = ct.c_int

    def direction(self, G, grad):
        """Return -(D^T G D)^-1 grad with fixed endpoints (interior rows only)."""
        G, grad = _array(G, 3), _array(grad, 2)
        m, d, cols = G.shape
        if cols != d or grad.shape != (m - 1, d):
            raise ValueError("expected G[m,d,d] and grad[m-1,d]")
        out = np.empty_like(grad)
        if self.lib.direction(m, d, G, grad, out):
            raise ValueError("expected symmetric positive definite blocks of dimension 1 to 32")
        return out

    def relax(self, path, W, bias, ridge, steps=6):
        """Minimize midpoint energy for softmax(W @ x + bias) with a ridge."""
        out = _array(path, 2).copy()
        f = _metric(out.shape[1], W, bias, ridge)
        if not isinstance(steps, int) or not 0 < steps <= _Size(-1).value:
            raise ValueError("steps must be a positive size_t")
        if self.lib.relax(f, len(out) - 1, out, steps):
            raise ValueError("invalid path, singular solve or failed line search")
        return out

    def ladder(self, loop, displacement, W, bias, ridge):
        """Transport a finite tip displacement along a sampled curve or loop."""
        path, v = _array(loop, 2), _array(displacement, 1).copy()
        f = _metric(path.shape[1], W, bias, ridge)
        if v.size != path.shape[1] or self.lib.ladder(f, len(path) - 1, path, v):
            raise ValueError("check dimensions or subdivide the curve for local transport")
        return v
