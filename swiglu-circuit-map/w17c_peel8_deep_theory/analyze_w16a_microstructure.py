"""W17-C. Read pinned JSON only. Emit the complete deterministic audit on stdout."""
import ast
import hashlib
import json
import sys
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from pathlib import Path
from statistics import median

getcontext().prec = 55
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PIN = {
    'w16a_results.json': '017245b214d61e5a5a3767b9721b9b405253d564f378657177239b2708794f19',
    'w14a_results.json': '12c9bd8e2edaa6687cfbfdd60728a13769da7f817e53a352be2ddec09776892e',
    'w14c_results.json': '6916e84ba364daf516eb15aba8e2166e317fb722f27dced3a4d8991d8da2ae39',
}
STAGES = [f'{role}_{i}' for i in range(24, 28) for role in ('attn', 'mlp')] + ['final_ln']
METRICS = ['raw_word_projection', 'lens_word', 'lens_digit']
EDITS = ['clean', 'par', 'perp', 'full']
SITES = ['24', '25', '26', '27', 'all']


def check(cond, why):
    if not cond:
        raise ValueError(str(why))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit(path):
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_bytes()))), path)


def read(file):
    raw = (ROOT / file).read_bytes()
    check(digest(raw) == PIN[file], file)
    return json.loads(raw, parse_float=Q)


def encode(record):
    # Fraction is always serialized as a string. No conversion through binary floats.
    return (json.dumps(record, sort_keys=True, indent=2, allow_nan=False,
                       default=str) + '\n').encode()


def dec(q):
    q = Q(q)
    return Decimal(q.numerator) / q.denominator


def root(q):
    return dec(q).sqrt()


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def compare(x, y):
    xx, yy, xy = dot(x, x), dot(y, y), dot(x, y)
    check(xx*yy > 0 and xy**2 <= xx*yy, 'Gram')
    return dict(dot=xy, norm2_B=xx, norm2_I=yy, cosine=dec(xy)/root(xx*yy),
                difference_norm=root(xx+yy-2*xy), norm_ratio_I_B=root(yy/xx),
                difference_over_B=root((xx+yy-2*xy)/xx))


def svd(spec):
    s = spec['singular_values']
    check(len(s) == 150 and s == sorted(s, reverse=True) and s[-1] > 0, 'spectrum')
    total = dot(s, s)
    cum, n = [], 0
    for a in s:
        n += a*a
        cum.append(n/total)
    for k in (1, 3):
        check(abs(cum[k-1] - spec['top'+str(k)]) < Q('1e-12'), 'top share')
    eff = (-sum(dec(a*a/total)*dec(a*a/total).ln() for a in s)).exp()
    check(abs(eff-dec(spec['effective_rank'])) < Decimal('1e-10'), 'entropy')
    ranks = {f'1e-{p}': sum(a*10**p > s[0] for a in s) for p in (1, 2, 3, 6, 9)}
    check(ranks['1e-9'] == spec['rank'], 'rank')
    return dict(energy=total, frobenius=root(total), ranks=ranks,
                modes_for_percent={str(p): next(i+1 for i, v in enumerate(cum) if 100*v >= p)
                                   for p in (50, 80, 90, 95, 99)},
                shares={str(i): cum[i-1] for i in (1, 3, 5, 10, 16, 32, 64)},
                stable_rank=total/s[0]**2, effective_rank=eff)


def spectra(m):
    return {**{s: m['traces'][s]['interaction_svd'] for s in STAGES},
            **{'product_'+k: v for k, v in m['product_svd'].items()}}


def trajectories(m):
    track, prev = {}, {}
    for k in STAGES:
        t = m['traces'][k]
        out = {}
        for metric in METRICS:
            d = t[metric]
            err = d['full_delta']-d['par_delta']-d['perp_delta']-d['interaction']
            check(abs(err) < Q('1e-12'), (k, metric))
            out[metric] = dict(closure_error=err, absolute_means_or_raw_shifts={
                e: d['clean']+d[e+'_delta'] for e in EDITS[1:]})
            if prev:
                out[metric]['change_from_previous'] = {a: v-prev[metric][a] for a, v in d.items()}
        if k != 'final_ln':
            r, w = (t[a] for a in METRICS[:2])
            out['lens_over_raw_contrast'] = {a: w[a]/v for a, v in r.items() if v}
            out['lens_minus_raw_contrast'] = {a: w[a]-v for a, v in r.items() if a != 'clean'}
        track[k], prev = out, t
    for key in METRICS[1:]:
        check(m['traces']['mlp_27'][key] == prev[key], key)
        err = prev[key]['interaction'] - m['controls']['full']['interaction_'+key[5:]]
        check(abs(err) < Q('0.0005'), 'readout')
        track['final_ln'][key]['lens_minus_scores_interaction'] = err
    return track


def transport(m):
    t, c, result = m['jvp'], m['controls'], {}
    for eps, e in t.items():
        result[eps] = {'perp_over_par': {a: e['perp'][a]/v for a, v in e['par'].items()}}
        for part in ['par', 'perp']:
            p = e[part]
            approx = (c[f'jvp_{part}_{eps}_1']['margin_word'] -
                      c[f'jvp_{part}_{eps}_-1']['margin_word'])/(2*Q(eps))
            slope = p['word_readout']
            check(abs(approx-slope) < Q('0.001'), 'independent FD')
            result[eps][part] = dict(post_over_raw=slope/p['raw_residual_word_readout'],
                post_over_raw_span_share=p['in_span_energy_fraction']/p['raw_residual_in_span_energy_fraction'],
                from_control_margins=approx, scoring_discrepancy=approx-slope,
                unit_secant_over_local=(c[part]['margin_word']-c['clean']['margin_word'])/slope)
    result['fine_minus_coarse'] = {
        k: {a: v-t['0.01'][k][a] for a, v in p.items()} for k, p in t['0.005'].items()}
    for k in ('attn_26', 'mlp_26'):
        result[k+'_finite_only'] = {a: m['traces'][k][a]['perp_delta']/m['traces'][k][a]['par_delta']
                                   for a in METRICS}
    return result


def overlap(a, b):
    return dict(kept=len(a & b), gained=len(b-a), lost=len(a-b), neither=150-len(a | b),
                gained_indices=sorted(b-a), lost_indices=sorted(a-b))


def factorial(f, vf, gf, mf):
    # Rows are indexed by live Gate first and live Value second.
    cross = f-vf-gf+mf
    g, v = (vf-mf+f-gf)/Q(2), (gf-mf+f-vf)/Q(2)
    check(g+v == f-mf, 'branch closure')
    return dict(live_minus_neither=f-mf, mixed=cross, gate_avg=g, value_avg=v,
                gate_given_clean_value=vf-mf, gate_given_live_value=f-gf,
                value_given_clean_gate=gf-mf, value_given_live_gate=f-vf)


def controls(m):
    c, sw = m['controls'], m['swaps']
    ids, digits = m['basis']['word'], m['basis']['digit']
    src, tgt = sw['source'], sw['target']
    check(len(c) == 114 and len(src) == len(tgt) == 150 and
          sorted(Counter(sw['owner']).values()) == [6]*25, 'panel')
    check(m['basis']['ranks'] == dict(both=30, word=20, digit=10, joint=60), 'rank')
    wins, labels = {}, {}
    for key, r in c.items():
        lab = ''.join('T' if w == ids[t] else 'S' if w == ids[s] else 'D' if w == digits[t] else 'x'
                      for w, s, t in zip(r['top'], src, tgt, strict=True))
        check([lab.count(a) for a in 'TSDx'] ==
              [r[a] for a in ('word_sub', 'orig_add', 'digit_hijack', 'other')], key)
        labels[key] = lab
        wins[key] = {i for i, a in enumerate(lab) if a == 'T'}
    base = wins['full']
    table = {}
    for key, r in c.items():
        z = wins[key]
        table[key] = dict(vs_full=overlap(base, z), distinct_owners=len({sw['owner'][i] for i in z}),
                          by_target=dict(Counter(tgt[i] for i in z)),
                          by_source=dict(Counter(src[i] for i in z)), win_indices=sorted(z),
                          source_word_minus_source_digit=r['margin_digit']-r['margin_word'])
        if 'interaction_word' in r:
            for name in ('word', 'digit'):
                z0, zp, zn, zf = [c[key[:-4]+part]['margin_'+name] for part in EDITS]
                stored = r['interaction_'+name]
                error = zf-zp-zn+z0-stored
                check(abs(error) < Q('1e-12'), key)
                table[key][name] = dict(roundoff=error, par_shift=zp-z0, perp_shift=zn-z0,
                    full_shift=zf-z0, attenuation=1-stored/c['full']['interaction_'+name])
    check(sum('interaction_word' in v for v in c.values()) == 23, 'systems')
    pairs = [('freeze_mlp_27_full','freeze_value_27_full'), ('cross_perp_gate_full','cross_par_gate_full'),
             ('par_energy_matched','par_2.0'), ('par_energy_matched','par_3.0')]
    for part in ('par', 'perp'):
        curve = [part+'_'+a for a in ('0.5', '1.0', '1.5', '2.0', '3.0')]
        pairs.extend(zip(curve, curve[1:]))
    compare_sets = {a+' to '+b: overlap(wins[a], wins[b]) for a, b in pairs}
    fac = {}
    for k in SITES:
        fac[k] = {}
        for e in EDITS:
            keys = [e]+[f'freeze_{j}_{k}_{e}' for j in ('value', 'gate', 'mlp')]
            rows = [c[j] for j in keys]
            result = {a: factorial(*(r[a] for r in rows)) for a in rows[0] if a != 'top'}
            corners = [keys[i] for i in [3, 1, 2, 0]]
            result['patterns_00_10_01_11'] = dict(Counter(map(''.join, zip(*(labels[j] for j in corners)))))
            result['opposite_diagonal_equal_ID_conflicts'] = [
                i for i, (a,b,d,f) in enumerate(zip(*(c[j]['top'] for j in corners)))
                if a == f and b == d and a != b]
            fac[k][e] = result
    segs = {}
    for j in ('gate', 'mlp', 'value'):
        key = f'freeze_{j}_27_full'
        a, b = wins[key], base
        possible = [i for i in range(150) if i not in a | b and c[key]['top'][i] != c['full']['top'][i]]
        segs[j] = dict(to_live=overlap(a, b), lost_to_source=sum(labels['full'][i]=='S' for i in a-b),
                       min_wins=len(a & b), max_wins=len(a | b)+len(possible),
                       possible_interior_only=possible)
    gaps = {e: c['cross_par_gate_'+e]['margin_word']-c['cross_perp_gate_'+e]['margin_word']
            for e in EDITS}
    split = dict(gaps=gaps, clean_fraction=gaps['clean']/gaps['full'],
                 difference_in_differences=gaps['full']-gaps['clean'],
                 par_to_full=overlap(wins['cross_par_gate_par'], wins['cross_par_gate_full']))
    return dict(cross_route=split, by_control=table, selected_pairs=compare_sets, branch_factorials=fac,
                last_affine_segment_ideal_bounds=segs), wins


def prior(m, old):
    check(m['hashes'] == old['hashes'] and old['tie'], 'checkpoints')
    path = old['E1']['tests']['D_ADD_to_W_SUB']
    h = path['h23']['1.0']
    for key, other in [('full','full'), ('par','both'), ('perp','perp')]:
        check(m['controls'][key]['top'] == h[other]['top'], 'W14 IDs')
    z = [f-p-n for f,p,n in zip(*(h[a]['margins'] for a in ('full','both','perp')), strict=True)]
    mean = sum(z)/len(z)
    gap = mean-m['controls']['full']['interaction_word']
    check(abs(gap) < Q('0.0005'), 'W14 shift')
    gains = {}
    for name in ('both', 'perp'):
        a = [root(1/u) for u in path['energy']['fractions'][name]]
        gains[name] = dict(min=min(a), max=max(a), median=median(a))
    return dict(W14_only_interactions=z, positive=sum(v > 0 for v in z), mean=mean,
                W14_minus_W16_interaction=gap, W14_per_swap_matching_gains=gains,
                W14_minus_W16_energy=path['energy']['pooled']['both']-m['energy_parallel'])


def analyze():
    audit(Path(__file__))
    x, y, z = [read(f) for f in PIN]
    for probe, exp in [('probe_w16a_superadditive_synergy_peel8.py', x['script_sha256']),
                       ('probe_w14a_unembed_scalpel_and_q_inversion.py', x['w14_source_sha256'])]:
        check(digest((ROOT/'scripts'/probe).read_bytes()) == exp, probe)
    b, i = (x['models'][k] for k in 'BI')
    check(b['swaps'] == i['swaps'] == dict(zip(('owner','source','target'), y['swaps']['SUB'][:3])), 'rows')
    out, wins = {}, {}
    for k, m in x['models'].items():
        ct, wins[k] = controls(m)
        e = m['energy_parallel']
        out[k] = dict(controls=ct, trajectory=trajectories(m), suffix_FD=transport(m),
                      svd={t: svd(v) for t,v in spectra(m).items()}, W14=prior(m, y['models'][k]),
                      pooled_norm_equivalents=dict(par=root(1/e), perp=root(1/(1-e))))
    bi = {'wins_B_to_I': {key: overlap(wins['B'][key], wins['I'][key]) for key in b['controls']},
          'spectrum': {}, 'stage_change': {}, 'trajectory_cosines': {}}
    for k, s in spectra(b).items():
        p, q = s['singular_values'], spectra(i)[k]['singular_values']
        r = compare(p, q)
        r['max_possible_matrix_difference'] = root(r['norm2_B']+r['norm2_I']+2*r['dot'])
        bi['spectrum'][k] = r
    # The four-point contrast is a scalar. Its B/I gap is decomposable into
    # projected gap and change of aggregate lens/raw ratio, not into RMS factors.
    bi['readout_gap_decomposition'] = {}
    for t in STAGES[:-1]:
        rb, ri = (m['traces'][t]['raw_word_projection']['interaction'] for m in (b,i))
        wb, wi = (m['traces'][t]['lens_word']['interaction'] for m in (b,i))
        sb, si = wb/rb, wi/ri
        a, c = (ri-rb)*(si+sb)/2, (si-sb)*(ri+rb)/2
        check(a+c == wi-wb, 'readout gap')
        bi['readout_gap_decomposition'][t] = dict(raw_part=a, ratio_part=c, total=a+c)
    for metric in METRICS:
        for field in ('par_delta','perp_delta','full_delta','interaction'):
            bi['trajectory_cosines'][metric+'_'+field] = compare(
                *[[m['traces'][t][metric][field] for t in STAGES[:-1]] for m in (b,i)])
    for t in STAGES:
        row = {}
        for a in METRICS:
            row[a] = {v: dict(I_minus_B=i['traces'][t][a][v]-u,
                              I_over_B=i['traces'][t][a][v]/u if u else None)
                      for v,u in b['traces'][t][a].items()}
        bi['stage_change'][t] = row
    bi['W14_per_swap_interactions'] = compare(*(out[k]['W14']['W14_only_interactions'] for k in 'BI'))
    matrices = [r['maps'] for m in z['models'].values() for layer in m['E3'].values() for r in layer.values()]
    check(len(matrices)==63, 'W14C slices')
    med = {a: median(r[a]['relative'] for r in matrices) for a in ('white','polar','aware')}
    whitening = dict(medians=med, ratio_of_medians=med['white']/med['aware'],
                     median_of_ratios=median(r['white']['relative']/r['aware']['relative'] for r in matrices))
    raw = (ROOT/'w16a_results.json').read_bytes()
    check(digest(raw) == PIN['w16a_results.json'], 'changed during analysis')
    original = json.loads(raw, parse_float=str)
    return dict(inputs=PIN, stage_order=STAGES, exact_source=original, derived=out, B_vs_I=bi, W14C_whitening=whitening,
                arithmetic='Source decimal literals retained as strings. Derived fractions use rational strings. Decimal roots/logs at 55 digits.',
                unavailable=['sublayer JVP', 'gate magnitude or preactivation', 'per-state RMS factors',
                             'singular vectors and residual cosines', 'full vocabulary logits or entropy'])


if __name__ == '__main__':
    sys.stdout.buffer.write(encode(analyze()))
