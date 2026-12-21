"""W17-A: final-token value-freeze interventions; CPU, offline, native prefix KV."""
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


def require(ok, msg):
    if not ok:
        raise RuntimeError(str(msg))


def native_cache(net, rows, peak):
    ids,end,path,pos = w14.w.prefixes(rows)
    x = net.head[ids]
    cache = {}
    for i in range(net.L):
        net.layer(i)
        _,a = net.attention(i,x,pos,path,end[:1])
        if i > peak:
            z = net.norm(x,net.get(net.prefix+'input_layernorm.weight').float())
            k = net.linear(z,'k','').reshape(len(x),net.kv,net.dim)
            left,right = k.chunk(2,-1)
            phase = torch.outer(pos.float(),net.freq)[:,None]
            k = torch.cat([left*phase.cos()-right*phase.sin(), left*phase.sin()+right*phase.cos()],-1)
            v = net.linear(z,'v','').reshape_as(k)
            cache[i] = k[path[end,:-1]],v[path[end,:-1]]
        y = x+a
        if i == net.L-1:
            final_y = y[end].clone()
        x = y+torch.cat([net.mlp(b) for b in y.split(1536)])
        if i == peak:
            h = x[end].clone()
    return h,cache,pos[end],x[end],final_y


def run_model(name):
    data = p.pin(name)
    tok = w14.w8.tokenizers.Tokenizer.from_file(data['path']+'/tokenizer.json')
    with w14.w8.safetensors.safe_open(w14.w8.PATHS[name]/'model.safetensors',framework='pt',device='cpu') as f:
        net = p.Decoder(name,f.get_tensor,data)
        peak = 20 if name == 'Q' else 23
        require(net.L == (24 if name == 'Q' else 28),(name,net.L))
        audit,_,_,_ = w14.spaces(net,data,tok)
        texts = w14.prompts()
        rows = []
        lookup = {}
        for key in ('D','W','AD','AW','BD','BW'):
            lookup[key] = np.arange(len(p.Y))+len(rows)
            rows.extend(tok.encode(s,add_special_tokens=False).ids for s in texts[key])
        h,cache,length,native_final,native_y = native_cache(net,rows,peak)
        # The reference mean is over the 142 original D/W prompts; report each panel separately.
        ni = torch.from_numpy(np.r_[lookup['D'],lookup['W']])
        y0 = native_y[ni]
        net.layer(net.L-1)
        z0 = net.norm(y0,net.get(net.prefix+'post_attention_layernorm.weight').float())
        g0,v0 = F.silu(net.linear(z0,'gate','')),net.linear(z0,'up','')
        down0 = net.get(net.prefix+'mlp.down_proj.weight').float()
        word0,digit0 = torch.tensor(data['word']),torch.tensor(data['answer'])
        static0 = F.linear((net.head[word0].mean(0)-net.head[digit0].mean(0))[None],down0.T)[0].abs()
        top64 = torch.argsort(static0,descending=True,stable=True)[:64]
        gz = (g0*v0).clone()
        gz[:,top64] = 0
        clean_states = dict(native=native_final[ni],zero_mlp=y0,
                            zero_static64=y0+F.linear(gz,down0),
                            mean_value=y0+F.linear(g0*v0.mean(0,keepdim=True),down0))
        clean_accuracy = {}
        for key,state in clean_states.items():
            top,_ = w14.patch_scores(net,state,data['answer']+audit['word'])
            clean_accuracy[key] = {}
            for j,kind in enumerate(('D','W')):
                codes = np.array(data['answer'] if kind == 'D' else data['word'])
                for panel_name,panel in w14.PANELS.items():
                    clean_accuracy[key][kind+'_'+panel_name] = dict(n=len(panel),correct=int((top[j*len(p.Y)+panel]==codes[p.Y[panel]]).sum()))
        ix,src,tgt,_ = swaps = p.swaps(w14.S)
        plans = [('D_ADD_to_W_SUB','D','W','ADD',w14.S,False),('W_ADD_to_D_SUB','W','D','ADD',w14.S,False)]
        for template in ('A','B'):
            for donor,recipient in (('D','W'),('W','D')):
                for op in ('ADD','SUB'):
                    plans.append((template+donor+'_'+op+'_to_'+template+recipient+'_'+op,template+donor,template+recipient,op,w14.PANELS[op],True))
        summaries = {}
        detail = None
        for label,donor,recipient,op,panel,fixed in plans:
            sw = w14.fixed_swaps(panel) if fixed else p.swaps(panel)
            ind,source,target,_ = sw
            own = torch.from_numpy(lookup[recipient][ind])
            delta = w14.contrast(h[lookup[donor]],sw,op).float()
            out = {}
            records = {}
            for size in torch.unique(length[own]):
                sel = torch.where(length[own]==size)[0]
                owners = own[sel]
                base = h[owners]
                net.cache = {i:tuple(t[:,:size] for t in pair) for i,pair in cache.items()}
                def forward(edit,mode=None,active=(),refs=None,collect=False):
                    x = base+edit
                    local = {}
                    for layer in range(peak+1,net.L):
                        net.layer(layer)
                        a = net.attention(layer,x,torch.full_like(owners,int(size)),sub=owners)[1]
                        if mode=='attn' and layer in active:
                            a = refs[layer]['a']
                        y = x+a
                        z = net.norm(y,net.get(net.prefix+'post_attention_layernorm.weight').float())
                        g,v = F.silu(net.linear(z,'gate','')),net.linear(z,'up','')
                        if collect:
                            local[layer] = dict(a=a.clone(),g=g.clone(),v=v.clone(),y=y.clone())
                        if layer in active and mode=='gate': g = refs[layer]['g']
                        if layer in active and mode=='value': v = refs[layer]['v']
                        m = net.linear(g*v,'down','')
                        if mode=='mlp' and layer in active: m = refs[layer]['m']
                        if collect: local[layer]['m'] = m.clone()
                        x = y+m
                    return x,local
                clean,refs=forward(torch.zeros_like(base),collect=True)
                full,live=forward(delta[sel],collect=True)
                vals={'clean':clean,'full':full}
                for mode,active in [('attn',list(range(peak+1,net.L))),('gate',list(range(peak+1,net.L))),('value',list(range(peak+1,net.L))),('mlp',[net.L-2]),('value',[net.L-1])]:
                    key=mode+'_'+('all' if len(active)>1 else str(active[0]))
                    vals[key]=forward(delta[sel],mode,active,refs)[0]
                for key,x in vals.items(): out.setdefault(key,[]).append((sel,x))
                if label=='D_ADD_to_W_SUB' and name in 'BI':
                    layer=net.L-1
                    net.layer(layer)
                    lv=live[layer]
                    g,v,vc=lv['g'],lv['v'],refs[layer]['v']
                    down=net.get(net.prefix+'mlp.down_proj.weight').float()
                    word=torch.tensor(data['word'])
                    digit=torch.tensor(data['answer'])
                    read=net.head[word[torch.from_numpy(target[sel.numpy()])]]-net.head[word[torch.from_numpy(source[sel.numpy()])]]
                    contributions=g*(v-vc)*F.linear(read,down.T)
                    static=F.linear((net.head[word].mean(0)-net.head[digit].mean(0))[None],down.T)[0].abs()
                    static_order=torch.argsort(static,descending=True,stable=True)
                    dynamic_order=torch.argsort(contributions,dim=1,stable=True)
                    rorders=[torch.randperm(len(static),generator=torch.Generator().manual_seed(seed)) for seed in (2101701,2101702,2101703)]
                    for k in (1,4,16,64,256,1024,len(static)):
                        for kind,order in [('static',static_order),('dynamic',dynamic_order)]+[(f'random{j}',a) for j,a in enumerate(rorders)]:
                            mask=torch.zeros_like(v)
                            if order.ndim==1: mask[:,order[:k]]=1
                            else: mask.scatter_(1,order[:,:k],1)
                            frozen=lv['y']+F.linear(g*(v+(vc-v)*mask),down)
                            out.setdefault(f'{kind}_{k if k<len(static) else "all"}',[]).append((sel,frozen))
                    diff=F.linear(g*(v-vc),down)
                    raw=F.linear(diff,net.head[torch.cat((word,digit))])
                    row=torch.arange(len(sel))
                    src0=torch.from_numpy(source[sel.numpy()]); tgt0=torch.from_numpy(target[sel.numpy()])
                    values=torch.stack([raw[row,tgt0],raw[row,src0],raw[row,10+tgt0],raw[:,:10].mean(1),raw[:,10:].mean(1)],1)
                    frozen=vals['value_'+str(layer)]
                    zfull=F.linear(net.exit(full),net.head)
                    zfrozen=F.linear(net.exit(frozen),net.head)
                    def entropy(z):
                        return torch.logsumexp(z,1)-(z.softmax(1)*z).sum(1)
                    extra=torch.stack([entropy(zfull),entropy(zfrozen),full.norm(dim=1),frozen.norm(dim=1),zfull[row,word[tgt0]]-zfrozen[row,word[tgt0]],zfull[row,word[src0]]-zfrozen[row,word[src0]]],1)
                    records.setdefault('raw',[]).append((sel,values))
                    records.setdefault('extra',[]).append((sel,extra))
            def assemble(parts):
                result=torch.empty((len(ind),)+parts[0][1].shape[1:],dtype=parts[0][1].dtype)
                for sel,x in parts: result[sel]=x
                return result
            targets=np.array(data['word'] if recipient=='W' else audit['word'][10:] if recipient.endswith('W') else data['answer'])[target]
            row={}
            for key,parts in out.items():
                state=assemble(parts)
                top,_=w14.patch_scores(net,state,data['answer']+audit['word'])
                row[key]=dict(hits=int((top==targets).sum()),top=top.tolist())
            if name in 'BI':
                prior = json.loads((ROOT/'w14a_results.json').read_text())['models'][name]['E1']['tests'][label]['h23']['1.0']['full']
                require(row['full']['top'] == prior['top'],('W14 replay',name,label))
                if label == 'D_ADD_to_W_SUB':
                    old = json.loads((ROOT/'w16a_results.json').read_text())['models'][name]['controls']
                    for here,there in [('full','full'),('value_27','freeze_value_27_full')]:
                        require(row[here]['top'] == old[there]['top'],('W16 replay',name,here))
            summaries[label]=row
            if records:
                detail={k:assemble(v).double().mean(0).tolist() for k,v in records.items()}
            w14.w8.status(name+' '+label+' complete')
        return dict(path=data['path'],hashes=data['hashes'],peak=peak,n_swaps=len(ix),controls=summaries,E1=detail,clean_accuracy=clean_accuracy,
                    E1_names=dict(raw=['target_word','original_word','target_digit','mean_word','mean_digit'],extra=['entropy_full','entropy_value_frozen','norm_full','norm_value_frozen','actual_delta_target_word','actual_delta_original_word']))


def main():
    require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))),'bare assert')
    result=dict(script_sha256=hashlib.sha256(SCRIPT.read_bytes()).hexdigest(),w14_sha256=EXPECTED,models={})
    with torch.inference_mode():
        for name in 'BIQ':
            result['models'][name]=run_model(name)
    (ROOT/'w17a_results.json').write_text(json.dumps(result,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')


if __name__=='__main__':
    main()
