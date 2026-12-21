"""Matrix and subblock diagnostics; all nulls use a caller-owned RNG."""
import numpy as np


def cartan(matrix):
    m = np.asarray(matrix, dtype=np.float64)
    if m.ndim != 2 or m.shape[0] != m.shape[1] or not np.isfinite(m).all():
        raise ValueError("expected a finite square matrix")
    return (m + m.T) / 2, (m - m.T) / 2


def ov_decomposition(output, value, rng, draws=100):
    o, v = np.asarray(output, dtype=float), np.asarray(value, dtype=float)
    if o.ndim != 2 or v.ndim != 2 or o.shape[1] != v.shape[0] or o.shape[0] != v.shape[1] or draws < 1:
        raise ValueError("expected O: (d,h), V: (h,d), and positive draws")
    def fraction(a, b):
        s, k = cartan(a @ b)
        denom = np.sum(s*s) + np.sum(k*k)
        if denom == 0:
            raise ValueError("zero OV product")
        return float(np.sum(k*k) / denom)
    observed = fraction(o, v)
    null = []
    for _ in range(draws):
        a, b = rng.standard_normal(o.shape), rng.standard_normal(v.shape)
        a *= np.linalg.norm(o) / np.linalg.norm(a)
        b *= np.linalg.norm(v) / np.linalg.norm(b)
        null.append(fraction(a, b))
    return {"skew_fraction": observed, "gaussian_product_null": np.array(null)}


def subblock_homeostasis(base, attention, mlp):
    h, a, m = (np.asarray(x, dtype=float) for x in (base, attention, mlp))
    if h.ndim != 2 or h.shape != a.shape or h.shape != m.shape or not all(np.isfinite(x).all() for x in (h,a,m)):
        raise ValueError("expected matching finite row matrices")
    nh, na, nm = (np.linalg.norm(x, axis=1) for x in (h,a,m))
    if np.any(nh == 0) or np.any(na == 0) or np.any(nm == 0):
        raise ValueError("zero vectors have undefined direction")
    u = h / nh[:, None]
    ar, mr = np.sum(a*u, axis=1), np.sum(m*u, axis=1)
    if len(ar) < 2 or np.std(ar) == 0 or np.std(mr) == 0:
        raise ValueError("radial correlation requires nonconstant samples")
    return {"cosine": np.sum(a*m, axis=1)/(na*nm), "radial_correlation": float(np.corrcoef(ar,mr)[0,1])}


def antipodal_census(rows, threshold=0.9):
    x = np.asarray(rows, dtype=float)
    if x.ndim != 2 or len(x) < 2 or not np.isfinite(x).all() or not 0 <= threshold <= 1:
        raise ValueError("expected finite rows and threshold in [0,1]")
    n = np.linalg.norm(x, axis=1)
    if np.any(n == 0):
        raise ValueError("zero row has undefined direction")
    u = x / n[:,None]
    c = u @ u.T
    i,j = np.triu_indices(len(x),1)
    partner_scores = -c.copy()
    np.fill_diagonal(partner_scores, -np.inf)
    partners = partner_scores.argmax(axis=1)
    pairs = [(int(a), int(b)) for a,b in zip(i,j) if -c[a,b] >= threshold]
    mutual = [(a,b) for a,b in pairs if partners[a] == b and partners[b] == a]
    return {"pairs": pairs, "mutual_pairs": mutual, "pair_count": len(i),
            "positive_count": int(np.count_nonzero(c[i,j] >= threshold))}
