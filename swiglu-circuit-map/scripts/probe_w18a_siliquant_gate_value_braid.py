"""W18-A partial probe: E1 Value-27 affine interval only.

E2 and E3 are not implemented; this is not a complete W18-A experiment.
"""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path

os.environ.update(MKL_CBWR='COMPATIBLE', MKL_DYNAMIC='FALSE', OMP_DYNAMIC='FALSE')
SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parent.parent
SOURCE = SCRIPT.with_name('probe_w14a_unembed_scalpel_and_q_inversion.py')
EXPECTED = '45962621ab2223faa5426416ad105c4837dc85105bc292250a688aa00b38ed5f'
if hashlib.sha256(SOURCE.read_bytes()).hexdigest() != EXPECTED:
    raise RuntimeError('W14 source hash mismatch')
spec = importlib.util.spec_from_file_location('w14a', SOURCE)
w14 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w14)
p, torch, np, F = w14.p, w14.torch, w14.np, w14.F
torch.set_num_interop_threads(1)
torch.use_deterministic_algorithms(True)
torch.manual_seed(2101601)


def require(value, message):
    if not value:
        raise RuntimeError(str(message))


def run_model(name):
    data = p.pin(name)
    with w14.w8.safetensors.safe_open(w14.w8.PATHS[name] / 'model.safetensors', framework='pt', device='cpu') as f:
        net = p.Decoder(name, f.get_tensor, data)
        require(net.L == 28, 'expected 28 layers')
        cloud, cache, length = w14.native_cache(net, data['ids']['digit'] + data['ids']['examples'])
        swaps = p.swaps(w14.S)
        ix, src, tgt, _ = swaps
        require(len(ix) == 150, 'expected 150 swaps')
        owner = torch.from_numpy(ix + len(p.Y))
        delta = w14.contrast(cloud['h23'][:len(p.Y)], swaps, 'ADD').float()
        result = torch.empty((5, len(ix), net.width), dtype=torch.float32)
        for size in torch.unique(length[owner]):
            sel = torch.where(length[owner] == size)[0]
            own = owner[sel]
            net.cache = {i: tuple(t[:, :size] for t in pair) for i, pair in cache.items()}
            x = torch.cat([cloud['h23'][own], cloud['h23'][own] + delta[sel]])
            owners = own.repeat(2)
            for layer in range(24, 28):
                net.layer(layer)
                a = net.attention(layer, x, torch.full_like(owners, int(size)), sub=owners)[1]
                y = x + a
                z = net.norm(y, net.get(net.prefix + 'post_attention_layernorm.weight').float())
                g = F.silu(net.linear(z, 'gate', ''))
                v = net.linear(z, 'up', '')
                if layer == 27:
                    n = len(sel)
                    gc, gl = g[:n], g[n:]
                    vc, vl = v[:n], v[n:]
                    down = net.get(net.prefix + 'mlp.down_proj.weight').float()
                    h0 = y[n:] + F.linear(gl * vc, down)
                    u = F.linear(gl * (vl - vc), down)
                    for j, t in enumerate((0., .25, .5, .75, 1.)):
                        result[j, sel] = h0 + t * u
                else:
                    x = y + net.linear(g * v, 'down', '')
        tops, _ = w14.patch_scores(net, result.reshape(-1, net.width), data['answer'] + data['word'])
        tops = tops.reshape(5, -1)
        targets = np.asarray(data['word'])[tgt]
        wins = tops == targets[None, :]
        previous = json.loads((ROOT / 'w16a_results.json').read_text())['models'][name]['controls']
        require(tops[0].tolist() == previous['freeze_value_27_full']['top'], (name, 'frozen replay'))
        require(tops[4].tolist() == previous['full']['top'], (name, 'live replay'))
        bounds = json.loads((ROOT / 'w17c_peel8_deep_theory/analysis.json').read_text())['derived'][name]['controls']['last_affine_segment_ideal_bounds']['value']
        candidates = bounds['possible_interior_only']
        shared = wins[0] & wins[-1]
        lost_shared = np.flatnonzero(shared & ~wins[1:4].all(axis=0)).tolist()
        interior_only = np.flatnonzero(~wins[0] & ~wins[-1] & wins[1:4].any(axis=0)).tolist()
        nonconvex = [int(i) for i in range(len(ix)) if any(wins[a, i] and not wins[b, i] and wins[c, i] for a in range(5) for b in range(a+1, 5) for c in range(b+1, 5))]
        counts = wins.sum(axis=1).tolist()
        return dict(grid=[0., .25, .5, .75, 1.], wins=counts, top=tops.tolist(),
                    shared_count=int(shared.sum()), shared_interior_losses=lost_shared,
                    interior_only=interior_only, candidates=candidates,
                    interior_only_outside_candidates=sorted(set(interior_only)-set(candidates)),
                    win_loss_win=nonconvex, monotone_nonincreasing=all(a >= b for a,b in zip(counts,counts[1:])),
                    hashes=data['hashes'])


def main():
    require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))), 'bare assert')
    output = dict(scope='PARTIAL: E1 only; E2 and E3 not run', script_sha256=hashlib.sha256(SCRIPT.read_bytes()).hexdigest(), models={})
    with torch.inference_mode():
        for name in 'BI':
            w14.w8.status('W18-A E1 ' + name + ' starting')
            output['models'][name] = run_model(name)
            w14.w8.status('W18-A E1 ' + name + ' complete')
    (ROOT / 'w18a_results.json').write_text(json.dumps(output, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n')


if __name__ == '__main__':
    main()
