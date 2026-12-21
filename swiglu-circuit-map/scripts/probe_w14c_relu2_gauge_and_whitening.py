"""W14-C. Offline, guarded, FP32 native forwards. FP64 operator tests."""
import ast
import hashlib
import importlib.util
import json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parents[1]
SOURCE = SCRIPT.with_name("probe_w14a_unembed_scalpel_and_q_inversion.py")
PRIOR = ROOT/"w14a_results.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


if sha(SOURCE) != "45962621ab2223faa5426416ad105c4837dc85105bc292250a688aa00b38ed5f" or (
        sha(PRIOR) != "12c9bd8e2edaa6687cfbfdd60728a13769da7f817e53a352be2ddec09776892e"):
    raise ValueError("W14-A pin")
spec = importlib.util.spec_from_file_location("w14a", SOURCE)
a = importlib.util.module_from_spec(spec)
spec.loader.exec_module(a)
p, w, w8, np, torch, F, check = a.p, a.w, a.w8, a.np, a.torch, a.F, a.check
SEED, N = 2101403, 128
KL_IDS = [7, 27, a.FOCUS[0], a.FOCUS[-2]]
TRACE = json.loads(PRIOR.read_text())["models"]
ROLES = ("q", "k", "v", "o", "gate", "up", "down")
H = np.ones((1, 1))
while len(H) < N:
    H = np.kron(H, [[1, 1], [1, -1]])
R = np.random.default_rng(SEED).choice([-1, 1], (N, 1))*H/np.sqrt(N)
check(np.allclose(R.T@R, np.eye(N), atol=1e-14), "rotation")


def energy(x):
    return float(np.vdot(x, x))


def peak(x, axis):
    return np.abs(x).max(axis=axis, keepdims=True)


def rtn(x, q=7, axis=1):
    step = peak(x, axis)/q
    return np.rint(x/np.where(step == 0, 1, step))*step


def schur(x, z, q):
    """Dyadic input fold, then compensate each rounded block on its suffix."""
    tiny = 1e-24
    d = np.exp2(np.floor(.5*np.log2((peak(z, 0)+tiny)/(peak(x, 0)+tiny))))
    work, z = x*d, z/d
    check(np.array_equal(work/d, x), "fold")
    h = z.T@z/len(z)
    h += np.eye(N)*(.15*np.trace(h)/N+tiny)
    for i in range(0, N, 16):
        j = i+16
        block = work[:, i:j]
        fixed = rtn(block, q)
        if j < N:
            work[:, j:] += (block-fixed)@np.linalg.solve(h[j:, j:], h[j:, i:j]).T
        block[:] = fixed
    return work/d


def quant(x, mode, z, edge):
    q = 15 if edge else 7
    if mode == "tensor":
        return rtn(x, axis=None)
    if mode == "row":
        return rtn(x)
    if mode == "group16":
        return rtn(x.reshape(-1, 16)).reshape(x.shape)
    if mode == "had":
        return rtn(x@R)@R.T
    if mode == "cat5":
        return rtn(x, q)
    if mode == "dyadic4":
        return schur(x, z, 7)
    if mode == "dyadicCat5":
        return schur(x, z, q)
    raise ValueError(mode)


def rational():
    out = {}
    for k in (1, 2):
        u, d, s, g = Q(3, 5), Q(-4, 7), Q(7, 3), Q(-2, 3) if k == 1 else Q(1)
        y = g*d*u**k
        check(g*(d/s**k)*(u*s)**k == y, "symmetry")
        # Scale the second moment of two equiprobable signs by 1/12.
        linear, finite = [], []
        for i, j in product((-1, 1), repeat=2):
            b, e = i*u/7, j*d/7
            l = g*(d*k*u**(k-1)*b+e*u**k)
            f = g*(d+e)*(u+b)**k-y
            check(f == l+g*(e*k*u**(k-1)*b+(k-1)*(d+e)*b*b), "remainder")
            check(g*(d+e)/s**k*((u+b)*s)**k-y == f, "pullback")
            linear.append(l*l)
            finite.append(str(f))
        mse = sum(linear)/48
        check(mse == (k*k+1)*y*y/(49*12), "uniform variance")
        out[k] = dict(y=str(y), first_mse=str(mse), finite=finite)
    return out


def gauge(x, u, d, gate, k, edge):
    """All arrays are in native coordinates except explicitly scaled weights."""
    z = x@u.T
    act = (lambda t: t*gate) if k == 1 else (lambda t: np.maximum(t, 0)**2)
    b = act(z)
    slope = gate if k == 1 else 2*np.maximum(z, 0)
    y = b@d.T
    den = energy(y)
    U, D = peak(u, 1).ravel(), peak(d, 0).ravel()
    A = ((slope**2).T@(x**2))*np.sum(d*d, axis=0)[:, None]
    B = (b*b).sum(0)
    # Fix the up maximum to 1. Minimum feasible down maximum t is optimal.
    t = max(D*U**k)
    lo, hi = (D/t)**(1/k), 1/U
    m = np.divide(A.sum(1), k*N*t*t*B, out=np.ones_like(B), where=B > 0)
    opt = np.clip(m**(1/(2*k+2)), lo, hi)
    static = (np.sqrt(k)*D/U)**(1/(k+1))
    scales = dict(base=np.ones(N), half=(D/U)**.5, cubic=(np.sqrt(2)*D/U)**(1/3),
                  optimal=opt, dyadic=np.exp2(np.rint(np.log2(static))),
                  down=D**(1/k), activation=1/np.maximum(peak(b, 0).ravel(), 1e-15)**(1/k))
    # Dead calibration channels have zero slope and zero output.
    scales["activation"][B == 0] = 1
    rows = {}
    closure = []
    cal, test = (p.A, p.S) if len(x) == 71 else (slice(64), slice(64, None))
    def scores(diff):
        return dict(relative=energy(diff)/den, calibration=energy(diff[cal])/energy(y[cal]),
                    heldout=energy(diff[test])/energy(y[test]))
    for label, c in scales.items():
        cp = c**k
        uc, dc = u*c[:, None], d/cp
        bc = act(x@uc.T)
        drift = energy(bc@dc.T-y)/den
        check(drift < 1e-24, ("orbit", drift))
        row = rows[label] = dict(orbit=drift, static=float(sum((U*c)**2+(D/cp)**2)),
                                 c=c.tolist(), methods={})
        if label == "dyadic":
            check(np.array_equal(rtn(uc)/c[:, None], rtn(u)) and
                  np.array_equal(rtn(dc, axis=0)*cp, rtn(d, axis=0)), "dyadic commutation")
        for mode in ("channel", "row", "tensor", "group16", "had", "cat5",
                     "dyadic4", "dyadicCat5", "actRow", "actChannel"):
            if mode.startswith("act"):
                # Factor homogeneous channel scales before rounding, including ties.
                aq = rtn(b, axis=0) if mode == "actChannel" else rtn(b*cp)/cp
                diff = (aq-b)@d.T
                loss = energy(diff)/den
                step = peak(b, 0) if mode == "actChannel" else peak(b*cp, 1)/cp
                noise = float(np.sum(np.broadcast_to(step, b.shape)**2*(d*d).sum(0))/(588*den))
                row["methods"][mode] = dict(**scores(diff), linear=loss, noise=noise)
                continue
            if mode == "channel":
                uq, dq = rtn(u), rtn(d, axis=0)
            else:
                # Up row/group rounding also commutes with a row multiplier.
                uq = quant(uc, mode, x[cal], edge)/c[:, None] if mode in (
                    "tensor", "dyadic4", "dyadicCat5") else quant(u, mode, x[cal], edge)
                dq = quant(dc, mode, b[cal]*cp, edge)*cp
            dz, dd = x@(uq-u).T, dq-d
            db = act(z+dz)-b
            first = (slope*dz)@d.T+b@dd.T
            exact = act(x@uq.T)@dq.T-y
            rem = (db-slope*dz)@d.T+db@dd.T
            closure.append(energy(exact-first-rem)/den)
            rec = row["methods"][mode] = dict(**scores(exact), linear=energy(first)/den,
                                               remainder=energy(rem)/den, crossings=int(((z>0)!=(z+dz>0)).sum()))
            if mode in ("channel", "row", "tensor", "group16", "cat5", "had"):
                def bounds(mat, down):
                    if mode == "had":
                        return peak(mat@R, 1)
                    if mode == "group16":
                        return np.repeat(peak(mat.reshape(-1, 16), 1), 16, 1).reshape(mat.shape)
                    return peak(mat, None if mode == "tensor" else (0 if down and mode == "channel" else 1))
                q = 15 if mode == "cat5" and edge else 7
                noise = (A*(bounds(uc, False)/c[:, None])**2).sum()
                noise += (B*np.broadcast_to(bounds(dc, True)*cp, d.shape)**2).sum()
                rec["noise"] = float(noise/(12*q*q*den))
    check(max(closure) < 1e-22, ("expansion", max(closure)))
    for metric in ("noise", "relative"):
        for mode in ("channel", "actChannel"):
            vals = [r["methods"][mode][metric] for r in rows.values()]
            check(np.allclose(vals, vals[0], atol=0, rtol=1e-12), mode)
    check(rows["optimal"]["methods"]["tensor"]["noise"] <=
          min(r["methods"]["tensor"]["noise"] for r in rows.values())*(1+1e-10), "tensor optimum")
    check(rows["half" if k == 1 else "cubic"]["static"] <=
          min(r["static"] for r in rows.values())*(1+1e-10), "static optimum")
    best = {mode:min(rows, key=lambda key: rows[key]["methods"][mode]["relative"])
            for mode in rows["base"]["methods"]}
    # Only weight-derived candidates may enter the out-of-sample comparison.
    selected = {mode:min(("base", "half", "cubic", "dyadic", "down"),
                         key=lambda key: rows[key]["methods"][mode]["calibration"]) for mode in best}
    return dict(rows=rows, best_finite=best, selected=selected, closure=max(closure),
                energy_per_token=den/len(x), edge=edge)


def paired(x, u, d, g, edge):
    return {name:gauge(x, u, d, g, k, edge) for k, name in enumerate(("swi", "sq"), 1)}


def synthetic():
    rng = np.random.default_rng(SEED)
    x, u, d, g = rng.normal(size=(4, N, N))
    zipf = np.arange(1, N+1, dtype=float)**-.85
    u *= zipf[rng.permutation(N), None]
    d *= zipf[rng.permutation(N)]
    def normalize(t):
        return t*np.sqrt(N/energy(t))
    def polar(t):
        l, _, v = np.linalg.svd(t)
        return l@v
    out = {}
    for key, op in (("zipf", normalize), ("polar", polar)):
        gate = x@op(g).T
        out[key] = paired(x, op(u), op(d), gate/(1+np.exp(-gate)), True)
    return out


def signs(z, gate, x, down):
    # Full hidden width, full FF width. Projection and diagonal energies suffice.
    fac = F.silu(gate).double()
    v = z.double()
    proj = x.double()@down.T
    norms = down.square().sum(1)
    out = {}
    for name, b in (("swi", fac*v), ("sq", v.relu().square())):
        h = b@down
        signed = b*proj
        check(torch.allclose(signed.sum(1), (h*x).sum(1), atol=1e-9), "projection")
        diagonal = b.square()@norms
        neg = (-signed).relu()
        total = neg.sum()
        check(total > 0 and diagonal.min() > 0, "nonzero")
        if name == "sq":
            check(b.min() >= 0 and torch.equal(signed < 0, (proj < 0)&(v > 0)), "cone")
        def frac(mask):
            return float(mask.double().mean())
        def share(mask):
            return float((neg*mask).sum()/total)
        cells = {}
        for s, t in product((False, True), repeat=2):
            mask = ((fac < 0) == s)&((v < 0) == t)
            key = ("g-" if s else "g+")+("v-" if t else "v+")
            cells[key] = dict(mass=share(mask), count=int(((signed < 0)&mask).sum()))
        check(abs(sum(c["mass"] for c in cells.values())-1) < 1e-10, "partition")
        num = h.square().sum(1)
        out[name] = dict(ratio=float(num.sum()/diagonal.sum()), mean_ratio=float((num/diagonal).mean()),
                         numerator=float(num.sum()), denominator=float(diagonal.sum()),
                         positive=frac(signed > 0), negative=frac(signed < 0), zero=frac(signed == 0),
                         negative_activation=frac(b < 0), negative_gate=frac(fac < 0) if name=="swi" else 0,
                         negative_preact=frac(v < 0), net_negative=frac(signed.sum(1) < 0),
                         negative_mass=float(total), positive_mass=float(signed.relu().sum()),
                         sites=b.numel(), value_share=share(v < 0), cone_share=share(proj < 0),
                         cells=cells if name=="swi" else {})
    return out


def feedback(net, ids, residual, att, z, gate, d, legacy=False):
    # Finite W14-A opposition along attention. It has a different reference
    # vector and a different baseline from the static sign calculation.
    x = residual[ids]
    t = net.norm(x, net.get(net.prefix+"post_attention_layernorm.weight").float())
    s, v = F.silu(gate[ids]).double(), z[ids].double()
    s0 = F.silu(net.linear(t, "gate", "")).double()
    v0 = net.linear(t, "up", "").double()
    att = att[ids].double()
    proj = (att@d.T)/att.square().sum(1, keepdim=True)
    value = ((s+s0)*(v-v0)*.5*proj).sum(1)
    g = ((v+v0)*(s-s0)*.5*proj).sum(1)
    delta = s*v-s0*v0
    gain = (delta*proj).sum(1)
    check(torch.allclose(gain, g+value, atol=1e-10), "q closure")
    drift = {}
    if len(ids) == 28:
        ref = TRACE[net.name]["q"]["native_focus_trace"][net.i]
        for key, measured in (("g", gain), ("gate", g), ("value", value)):
            drift[key] = float(np.max(np.abs(measured.numpy()-np.ravel(ref[key]))))
        if legacy:
            check(max(drift.values()) < .002, ("W14-A trace", drift))
    hit = gain < 0
    sq = v.relu().square()-v0.relu().square()
    sqgain = (sq*proj).sum(1)
    wt = (-(sq*proj)).relu()
    return dict(n=len(ids), trace_error=drift, negative=int(hit.sum()), sq_negative=int((sqgain < 0).sum()),
                sq_falling_share=float((wt*(sq < 0)).sum()/wt.sum()),
                gain=float(gain[hit].sum()), value=float(value[hit].sum()), gate=float(g[hit].sum()))


def spectral(x, z, edge):
    # z is the actual native input to this projection, one row per prompt.
    l, s, vt = np.linalg.svd(x, full_matrices=False)
    cov = z.T@z/len(z)
    ev, vec = np.linalg.eigh(cov)
    r = np.sqrt(np.mean(s*s))
    weights = ((vt@cov)*vt).sum(1)
    den = np.dot(s*s, weights)
    check(np.isclose(den, energy(z@x.T)/len(z), rtol=1e-10, atol=0), "trace")
    polar = r*(l@vt)
    # Fit on ADD only. Keep the leading four activation directions exactly.
    train = z[p.A]
    lam, basis = np.linalg.eigh(train.T@train/len(train))
    tau = lam.mean()
    f = tau/(np.maximum(0, lam)+tau)
    f[-4:] = 0
    aware = x+(((polar-x)@basis)*f)@basis.T
    check(np.linalg.norm((aware-x)@basis[:, -4:]) < 1e-10, "protected space")
    maps = dict(raw=x, white=l@vt, polar=polar, aware=aware)
    out = dict(radius=float(r), smax=float(s[0]), smin=float(s[-1]),
               top1=float((vt[0]@vec[:, -1])**2), top4=energy(vt[:4]@vec[:, -4:])/4,
               top4_power=float(weights[:4].sum()/ev.sum()), energy=float(den),
               alignment=float(den/(r*r*ev.sum())), maps={})
    for name, m in maps.items():
        diff = m-x
        loss = energy(z@diff.T)/len(z)/den
        iso = energy(diff)/energy(x)
        if name != "aware":
            target = dict(raw=s, white=1., polar=r)[name]
            check(abs(loss-np.dot((target-s)**2, weights)/den) < 1e-9*(1+loss), "spectral")
        row = out["maps"][name] = dict(relative=float(loss), isotropic=iso,
            heldout=energy(z[p.S]@diff.T)/energy(z[p.S]@x.T), ptq={})
        norm = energy(z@m.T)
        for mode in ("row", "had", "group16", "cat5", "dyadic4", "dyadicCat5"):
            quantized = quant(m, mode, train, edge)
            e = quantized-m
            item = row["ptq"][mode] = dict(relative=energy(z@e.T)/norm, weight=energy(e)/energy(m),
                                            total=energy(z@(quantized-x).T)/(den*len(z)),
                                            heldout=energy(z[p.S]@e.T)/energy(z[p.S]@m.T))
            if mode in ("row", "had"):
                item["peaks"] = energy(peak(m if mode=="row" else m@R, 1))
                item["trace"] = float(((e@cov)*e).sum())
                check(abs(item["trace"]*len(z)-energy(z@e.T)) < 1e-9*(1+norm), "ptq trace")
    return out, maps


def flat_control():
    o = np.array([[3., -4.], [4., 3.]])/5
    h = np.array([[1., 1.], [1., -1.]])/np.sqrt(2)
    err = [energy(t-rtn(t)) for t in (o, o@h)]
    check(err[0] > 1e-4 and err[1] < 1e-28, "flat control")
    return err


class Probe(p.Decoder):
    """One independent live branch per edited matrix, layer and spectral map."""
    def linear(self, t, part, short):
        y = super().linear(t, part, short)
        if not self.observe:
            return y
        if part in ("gate", "up"):
            self.pre[part] = y[:self.native].clone()
            self.input = t[:self.native]
        if self.i in (0, 11, 23):
            mat = self.weights[part][0][:N, :N].double().numpy()
            stats, maps = spectral(mat, t[self.end, :N].double().numpy(), self.i in (0, 23))
            self.e3[self.i][part] = stats
            for key, alt in maps.items():
                if key == "raw":
                    continue
                start = self.offset+(ROLES.index(part)*3+("white", "polar", "aware").index(key))*self.size
                sl = slice(start, start+self.size)
                y[sl, :N] += t[sl, :N]@torch.from_numpy(alt-mat).float().T
        return y


@torch.inference_mode()
def measure(net, data):
    ids, end, path, pos = w.prefixes(data["ids"]["digit"])
    check(torch.all(pos[end] == 5), "length")
    focus = path[end[a.FOCUS], :4].flatten()
    legacy = path[a.FOCUS, :4].flatten()
    check(torch.all(pos[legacy] < 4) and not torch.equal(legacy, focus), "legacy routes")
    prefix = path[end, :4].flatten()
    nodes = path[end[KL_IDS]].flatten()
    local = torch.arange(len(nodes)).view(-1, 6).repeat_interleave(6, 0)
    x = net.head[ids]
    e1, e2, e3 = {}, {}, {}
    net.native, net.end, net.size, net.e3 = len(ids), end, len(nodes), e3
    for i in range(net.L):
        net.i, net.pre, net.observe = i, {}, i in (0, 11, 12, 20, 23)
        net.layer(i)
        if i in (0, 11, 23):
            e3[i] = {}
            net.offset = len(x)
            copies = 22 if i == 0 else 21  # unedited replay after the first 21
            starts = len(x)+torch.arange(copies)*len(nodes)
            path = torch.cat([path, (local+starts[:, None, None]).flatten(0, 1)])
            x = torch.cat([x, x[nodes].repeat(copies, 1)])
            pos = torch.cat([pos, pos[nodes].repeat(copies)])
        _, att = net.attention(i, x, pos, path, end[:1])
        y = x+att
        mlp = net.mlp(y)
        net.observe = False
        if net.pre:
            gate, v = net.pre["gate"], net.pre["up"]
            down = net.weights["down"][0]
            if i in (0, 12, 23):
                def block(part):
                    return net.weights[part][0][:N, :N].double().numpy()
                xx = net.input[end, :N].double().numpy()
                gg = xx@block("gate").T
                e1[i] = paired(xx, block("up"), block("down"), gg/(1+np.exp(-gg)), i in (0, 23))
            if i in (0, 11, 20, 23):
                d = down.T.double()
                e2[i] = {tag:signs(v[ix], gate[ix], net.input[ix], d)
                         for tag, ix in (("read", end), ("prefix", prefix))}
                for tag, ix in (("q", prefix), ("focus", focus), ("legacy", legacy)):
                    e2[i][tag] = feedback(net, ix, x, att, v, gate, d, tag=="legacy")
                del d
        x = y+mlp
    read = x[len(ids):].view(64, len(KL_IDS), 6, -1)[:, :, -1].flatten(0, 1)
    logits = F.linear(net.exit(torch.cat([x[end], read])), net.head)
    top = logits[:len(end)].argmax(1).tolist()
    check(top == a.REF["models"][net.name]["native"]["digit"]["top"], "native replay")
    base = logits[KL_IDS].double().log_softmax(-1)
    changed = logits[len(end):].double().log_softmax(-1).view(64, len(KL_IDS), -1)
    kl = (base.exp()*(base-changed)).sum(-1)
    check(float(kl.min()) > -1e-10, "KL")
    replay = kl[21].tolist()
    check(max(replay) < 1e-8, ("KL control", replay))
    kl = torch.cat([kl[:21], kl[22:]])
    j = 0
    for layer in e3.values():
        for role in ROLES:
            for key in ("raw", "white", "polar", "aware"):
                layer[role]["maps"][key]["kl"] = [0.]*len(KL_IDS) if key == "raw" else kl[j].tolist()
                j += int(key != "raw")
    check(j == len(kl), "branch count")
    return dict(E1=e1, E2=e2, E3=e3, replay=replay, focus_nodes=focus.tolist(), legacy_nodes=legacy.tolist(),
                top=top, ids=data["ids"]["digit"], path=data["path"],
                hashes=data["hashes"], width=net.width, layers=net.L)


def model(name):
    data = p.pin(name)
    w8.status(name+" pinned")
    with w8.safetensors.safe_open(w8.PATHS[name]/"model.safetensors", framework="pt", device="cpu") as f:
        return measure(Probe(name, f.get_tensor, data), data)


def main():
    count = sum(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(SCRIPT.read_text())))
    check(count == 0, "AST")
    out = dict(script_sha256=sha(SCRIPT), prior_sha256=sha(PRIOR), ast_asserts=count, seed=SEED,
               slice=N, prompts=p.DIGIT, focus=a.FOCUS, kl_ids=KL_IDS, heldout=p.S.tolist(),
               rational=rational(), flat_control=flat_control(), synthetic=synthetic(), models={})
    w8.status("synthetic complete")
    for name in "QBI":
        out["models"][name] = model(name)
        w8.status(name+" complete")
    (ROOT/"w14c_results.json").write_text(json.dumps(out, sort_keys=True, separators=(",", ":"),
                                                     allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
