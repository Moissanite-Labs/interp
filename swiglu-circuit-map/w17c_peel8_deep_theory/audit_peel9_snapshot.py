"""Optional, independent cross-check on the W17-A saved normal-mode snapshot."""
import ast
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

root = Path(__file__).resolve().parent.parent


def check(test, why):
    if not test:
        raise ValueError(why)


def sha(file):
    return hashlib.sha256((root/file).read_bytes()).hexdigest()


def main():
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_bytes()))), 'AST')
    path = 'w17a_work/r4_norm.json'
    pins = {path:'65c5b60a808a13ab908ba4ad3094098fa4627c5d5c1077e7b856a67b37c0db29',
            'w16a_results.json':'017245b214d61e5a5a3767b9721b9b405253d564f378657177239b2708794f19'}
    check(all(sha(k)==v for k,v in pins.items()), 'input changed')
    new, old = (json.loads((root/p).read_bytes(), parse_float=Q) for p in pins)
    check(sha('scripts/probe_w17a_value27_brake_peel9.py') == new['script_sha256'], 'probe')
    out = {'sha256':pins, 'script_sha256':new['script_sha256'], 'models':{}}
    for key, m in new['models'].items():
        rows = m['controls']
        a = rows['D_ADD_to_W_SUB']
        b = rows['W_ADD_to_D_SUB']
        result = out['models'][key] = {}
        for label, row in [('forward',a), ('reverse',b)]:
            result[label] = {p:r['hits'] for p,r in row.items()}
        if key == 'Q':
            continue
        base = old['models'][key]
        check(base['hashes'] == m['hashes'], 'model')
        c = base['controls']
        for name in ['full','clean','gate_all','mlp_26','attn_all','value_all','value_27']:
            ref = name if name in ('full','clean') else 'freeze_'+name+'_full'
            check(a[name]['top'] == c[ref]['top'], (name, key))
        result['verified_control_sets'] = 7
        extra = dict(zip(m['E1_names']['extra'], m['E1']['extra'], strict=True))
        raw = dict(zip(m['E1_names']['raw'], m['E1']['raw'], strict=True))
        margin = extra['actual_delta_target_word']-extra['actual_delta_original_word']
        err = margin-(c['full']['margin_word']-c['freeze_value_27_full']['margin_word'])
        check(abs(err) < Q('1e-4'), 'W16 vs W17')
        result.update(extra=extra, raw=raw, mean_actual_margin_delta=margin, W17_minus_W16=err,
                      entropy_change=extra['entropy_full']-extra['entropy_value_frozen'],
                      norm_change=extra['norm_full']-extra['norm_value_frozen'])
    print(json.dumps(out, sort_keys=True, indent=2, default=str))


if __name__ == '__main__':
    main()
