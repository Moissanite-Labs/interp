"""W16-A: W14-A replay, norm controls and suffix mechanistic interventions.

The prefix is always native and fixed. Sublayer freezing is at the final token.
"""
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path

# Configure MKL before the inherited W8 module imports NumPy or PyTorch.
# A fixed code branch and static thread counts prevent run-to-run reductions
# from depending on the host's changing load.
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


def svd_stats(t):
    s = torch.linalg.svdvals(t.double())
    q = s.square()
    total = q.sum()
    if total.item() == 0:
        return dict(rank=0, effective_rank=0., top1=0., top3=0.)
    prob = q / total
    nz = prob[prob > 0]
    return dict(rank=int((s > s[0] * 1e-9).sum()),
                effective_rank=float(torch.exp(-(nz * nz.log()).sum())),
                top1=float(prob[0]), top3=float(prob[:3].sum()),
                singular_values=s.tolist())


def model(name):
    data = p.pin(name)
    tok = w14.w8.tokenizers.Tokenizer.from_file(data['path']+'/tokenizer.json')
    with w14.w8.safetensors.safe_open(w14.w8.PATHS[name]/'model.safetensors', framework='pt', device='cpu') as f:
        net = p.Decoder(name, f.get_tensor, data)
        audit, spaces, head, effective = w14.spaces(net,data,tok)
        rows = data['ids']['digit'] + data['ids']['examples']
        cloud, cache, length = w14.native_cache(net,rows)
        swaps = p.swaps(w14.S)
        ix, src, tgt, _ = swaps
        require(len(ix)==150, '150 swaps')
        owners = torch.from_numpy(ix + len(p.Y))
        source = cloud['h23'][owners]
        delta = w14.contrast(cloud['h23'][:len(p.Y)], swaps, 'ADD').double()
        par = w14.project(delta, spaces['both'])
        perp = delta-par
        generator = torch.Generator().manual_seed(2101601+ord(name))
        rand = torch.randn(delta.shape, generator=generator, dtype=torch.float64)
        rp = w14.project(rand,spaces['both'])
        rq = rand-rp
        rp = F.normalize(rp)*par.norm(dim=1,keepdim=True)
        rq = F.normalize(rq)*perp.norm(dim=1,keepdim=True)
        require((perp@head.T).abs().max().item()<1e-10, 'projection')
        controls = {'clean':torch.zeros_like(delta),'full':delta,'par':par,'perp':perp,
                    'par_random_perp':par+rq,'random_par_perp':rp+perp}
        for alpha in (.5,1.,1.5,2.,3.):
            for label,part in [('par',par),('perp',perp)]:
                controls[f'{label}_{alpha}'] = alpha*part
        for label,part in [('par',par),('perp',perp)]:
            controls[label+'_energy_matched'] = part*delta.norm(dim=1,keepdim=True)/part.norm(dim=1,keepdim=True)
        # Symmetric directional finite differences at two step sizes around clean.
        for eps in (.01,.005):
            for label,part in [('par',par),('perp',perp)]:
                for sign in (-1,1):
                    controls[f'jvp_{label}_{eps}_{sign}'] = sign*eps*part
        n = len(ix)
        read_word = net.head[torch.tensor(data['word'])[tgt]] - net.head[torch.tensor(data['word'])[src]]
        read_digit = net.head[torch.tensor(data['word'])[tgt]] - net.head[torch.tensor(data['answer'])[src]]
        results = {}
        traces = {}
        product_interactions = {}
        # Process equal prefix lengths separately: cache uses native prefix keys/values.
        for size in torch.unique(length[owners]):
            sel = torch.where(length[owners]==size)[0]
            count = len(sel)
            own = owners[sel]
            net.cache = {i:tuple(t[:,:size] for t in pair) for i,pair in cache.items()}
            base = source[sel]
            def attention(i,x,owner):
                pos = torch.full_like(owner,int(size))
                return net.attention(i,x,pos,sub=owner)[1]
            def gv(y):
                z = net.norm(y,net.get(net.prefix+'post_attention_layernorm.weight').float())
                return F.silu(net.linear(z,'gate','')),net.linear(z,'up','')
            def run(edits, mode=None, active=(), refs=None, collect=False):
                keys = list(edits)
                x = torch.cat([base+edits[k][sel].float() for k in keys])
                owner = own.repeat(len(keys))
                local = {}
                for layer in range(24,28):
                    net.layer(layer)
                    a = attention(layer,x,owner)
                    if mode=='attn' and layer in active:
                        a = refs[layer]['a'][0].repeat(len(keys),1)
                    y = x+a
                    if collect:
                        local[f'attn_{layer}'] = y.reshape(len(keys),count,-1).clone()
                    g,v = gv(y)
                    if collect:
                        local[f'gate_{layer}'] = g.reshape(len(keys),count,-1).clone()
                        local[f'value_{layer}'] = v.reshape(len(keys),count,-1).clone()
                    if layer in active and mode in ('gate','value','cross_perp_gate','cross_par_gate'):
                        if mode=='gate':
                            g = refs[layer]['g'][0].repeat(len(keys),1)
                        elif mode=='value':
                            v = refs[layer]['v'][0].repeat(len(keys),1)
                        else:
                            gi,vi = (3,2) if mode=='cross_perp_gate' else (2,3)
                            g = refs[layer]['g'][gi].repeat(len(keys),1)
                            v = refs[layer]['v'][vi].repeat(len(keys),1)
                    m = net.linear(g*v,'down','')
                    if mode=='mlp' and layer in active:
                        m = refs[layer]['m'][0].repeat(len(keys),1)
                    x = y+m
                    if collect:
                        local[f'a_{layer}'] = a.reshape(len(keys),count,-1).clone()
                        local[f'm_{layer}'] = m.reshape(len(keys),count,-1).clone()
                        local[f'mlp_{layer}'] = x.reshape(len(keys),count,-1).clone()
                return x.reshape(len(keys),count,-1),local
            basic = {k:controls[k] for k in ('clean','full','par','perp')}
            states, local = run(basic,collect=True)
            refs = {i:{t:local[f'{t if t in ("a","m") else {"g":"gate","v":"value"}[t]}_{i}'] for t in ('a','m','g','v')} for i in range(24,28)}
            def save(name_, x):
                results.setdefault(name_,[]).append((sel,x.clone()))
            for j,k in enumerate(basic): save(k,states[j])
            local['final_ln'] = net.exit(local['mlp_27'].reshape(-1,net.width)).reshape(4,count,-1)
            for step in [f'{kind}_{i}' for i in range(24,28) for kind in ('attn','mlp')]+['final_ln']:
                h = local[step]
                inter = h[1]-h[2]-h[3]+h[0]
                vals = torch.stack([((h[j]-h[0])*read_word[sel]).sum(-1) for j in range(4)])
                lens = h if step == 'final_ln' else net.exit(h.reshape(-1,net.width)).reshape(4,count,-1)
                wvals = torch.stack([(lens[j]*read_word[sel]).sum(-1) for j in range(4)])
                dvals = torch.stack([(lens[j]*read_digit[sel]).sum(-1) for j in range(4)])
                traces.setdefault(step,[]).append((sel,inter,vals,wvals,dvals))
            for i in range(24,28):
                g,v=local[f'gate_{i}'],local[f'value_{i}']
                prod=g*v
                pi=prod[1]-prod[2]-prod[3]+prod[0]
                product_interactions.setdefault(str(i),[]).append((sel,pi))
            other={k:v for k,v in controls.items() if k not in basic}
            # Batching keeps the attention prefix cache fixed and limits memory.
            for start in range(0,len(other),4):
                group=dict(list(other.items())[start:start+4])
                out,_=run(group)
                for j,k in enumerate(group): save(k,out[j])
            # Freeze clean activations for each of the four causal baselines.
            for mode in ('attn','mlp','gate','value'):
                for active in ([24,25,26,27],*[ [i] for i in range(24,28)]):
                    suffix='all' if len(active)==4 else str(active[0])
                    out,_=run(basic,mode,active,refs)
                    for j,k in enumerate(basic): save(f'freeze_{mode}_{suffix}_{k}',out[j])
            for mode in ('cross_perp_gate','cross_par_gate'):
                out,_=run(basic,mode,[24,25,26,27],refs)
                for j,k in enumerate(basic): save(f'{mode}_{k}',out[j])
        def assemble(parts):
            shape=(n,)+tuple(parts[0][1].shape[1:])
            out=torch.empty(shape,dtype=parts[0][1].dtype)
            for ix_,v in parts: out[ix_]=v
            return out
        states={k:assemble(v) for k,v in results.items()}
        # Keep unrestricted-vocabulary argmax, but select the small readout set.
        ids=data['answer']+audit['word']
        summary={}
        for name_,state in states.items():
            top,sel = w14.patch_scores(net,state,ids)
            r=np.arange(n)
            word=np.asarray(data['word'])
            digits=np.asarray(data['answer'])
            summary[name_]=dict(word_sub=int((top==word[tgt]).sum()),
                digit_hijack=int((top==digits[tgt]).sum()),orig_add=int((top==word[src]).sum()),
                other=int(((top!=word[tgt]) & (top!=digits[tgt]) & (top!=word[src])).sum()),
                margin_word=float((sel[r,10+tgt]-sel[r,10+src]).mean()),
                margin_digit=float((sel[r,10+tgt]-sel[r,src]).mean()),top=top.tolist())
        for tag in ('','cross_perp_gate_','cross_par_gate_',*[f'freeze_{mode}_{s}_' for mode in ('attn','mlp','gate','value') for s in ('all','24','25','26','27')]):
            c,full,pa,pe=(summary[tag+k] for k in ('clean','full','par','perp'))
            full['interaction_word']=full['margin_word']-pa['margin_word']-pe['margin_word']+c['margin_word']
            full['interaction_digit']=full['margin_digit']-pa['margin_digit']-pe['margin_digit']+c['margin_digit']
        old=json.loads((ROOT/'w14a_results.json').read_text())['models'][name]['E1']['tests']['D_ADD_to_W_SUB']['h23']['1.0']
        for k,prior in [('full','full'),('par','both'),('perp','perp')]:
            require(summary[k]['word_sub']==old[prior]['hits'] and summary[k]['top']==old[prior]['top'], ('W14 replay',name,k))
        lens_stats={}
        for step,parts in traces.items():
            ii=assemble([(a,b) for a,b,*_ in parts])
            entry={'interaction_svd':svd_stats(ii)}
            for index,key in [(2,'raw_word_projection'),(3,'lens_word'),(4,'lens_digit')]:
                values=assemble([(part[0],part[index].T) for part in parts]).T
                mean=values.double().mean(1)
                entry[key]={'clean':float(mean[0]),'full_delta':float(mean[1]-mean[0]),'par_delta':float(mean[2]-mean[0]),'perp_delta':float(mean[3]-mean[0]),'interaction':float(mean[1]-mean[2]-mean[3]+mean[0])}
            lens_stats[step]=entry
        product_stats={k:svd_stats(assemble(v)) for k,v in product_interactions.items()}
        # JVP is estimated at clean by symmetric finite differences, not a finite intervention.
        jvp={}
        for eps in (.01,.005):
            vals={}
            for part in ('par','perp'):
                d=(net.exit(states[f'jvp_{part}_{eps}_1'])-net.exit(states[f'jvp_{part}_{eps}_-1']))/(2*eps)
                projected=w14.project(d.double(),spaces['both'])
                raw=(states[f'jvp_{part}_{eps}_1']-states[f'jvp_{part}_{eps}_-1'])/(2*eps)
                raw_projected=w14.project(raw.double(),spaces['both'])
                vals[part]={'raw_residual_in_span_energy_fraction':float(raw_projected.square().sum()/raw.double().square().sum()),
                            'raw_residual_word_readout':float((raw.double()*read_word.double()).sum(-1).mean()),
                            'word_readout':float((d.double()*read_word.double()).sum(-1).mean()),
                            'digit_readout':float((d.double()*read_digit.double()).sum(-1).mean()),
                            'in_span_energy_fraction':float(projected.square().sum()/d.double().square().sum())}
            jvp[str(eps)]=vals
        energy=par.square().sum()/delta.square().sum()
        return dict(path=data['path'],hashes=data['hashes'],basis=audit,swaps={'owner':ix.tolist(),'source':src.tolist(),'target':tgt.tolist()},
            energy_parallel=float(energy),controls=summary,traces=lens_stats,product_svd=product_stats,jvp=jvp)


def main():
    require(not any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(SCRIPT.read_text()))),'bare assert')
    with torch.inference_mode():
        output={'script_sha256':hashlib.sha256(SCRIPT.read_bytes()).hexdigest(),'w14_source_sha256':EXPECTED,
                'note':'Freeze and split interventions apply at the final token only, with native prefix KV. Scores are unrestricted-vocabulary argmax.',
                'models':{}}
        for name in 'BI':
            w14.w8.status('W16-A '+name+' starting')
            output['models'][name]=model(name)
            w14.w8.status('W16-A '+name+' complete')
    (ROOT/'w16a_results.json').write_text(json.dumps(output,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')


if __name__=='__main__':
    main()
