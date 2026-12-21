"""W14-A. Guarded CPU FP32, FP64 geometry and reductions. Zero-based layers."""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parents[1]
PRIOR = ROOT/"w13a_results.json"
SOURCE = SCRIPT.with_name("probe_w13a_changed_code_and_prefix_q.py")
if hashlib.sha256(PRIOR.read_bytes()).hexdigest() != "4b348cdd1f4c84bf6581ef16253bc2a28e76ccd0358657a47331d53aac4e5f54":
    raise ValueError("W13 results")
REF = json.loads(PRIOR.read_text())
if hashlib.sha256(SOURCE.read_bytes()).hexdigest() != REF["script_sha256"]:
    raise ValueError("W13 script")
spec = importlib.util.spec_from_file_location("w13",SOURCE)
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
w,w8,np,torch,F,check = p.w,p.w8,p.np,p.torch,p.F,p.check
A,S,Y = p.A,p.S,p.Y
PANELS = dict(ADD=A,SUB=S)
SEED = 2101401
GAINS = (.5,1.,1.5,2.)
QREF = REF["models"]["Q"]
ONE = REF["audits"]["Q"]["answer"][1]
FOCUS = [int(i) for i in S if QREF["native"]["digit"]["top"][i] !=
         QREF["E4"]["scopes"]["prefix_only"]["top"][0][i]]


def project(x,u):
    return (x@u.T)@u


def span(v):
    _,s,u = torch.linalg.svd(v,full_matrices=False)
    rank = int((s>s[0]*1e-9).sum())
    check(rank==6,s)
    return u[:rank]


def outcomes(net,x,truth):
    """Full vocabulary, with argmax tie breaking and true-vs-best-other margins."""
    store = []
    for part,t in zip(x.split(384),truth.split(384)):
        z = F.linear(net.exit(part),net.head)
        rows = torch.arange(len(z))
        top = z.argmax(1)
        true = z[rows,t].double()
        lp = true-z.double().logsumexp(1)
        one = true-z[:,ONE].double()
        z[rows,t] = -torch.inf
        best,other = z.max(1)
        store.append(dict(top=top,competitor=other,margin=true-best,logp=lp,vs_one=one))
    return {k:torch.cat([a[k] for a in store]).numpy() for k in store[0]}


def summarize(z,base,ix,truth):
    hit = z["top"][ix]==truth[ix]
    was = base["top"][ix]==truth[ix]
    out = dict(n=len(ix),correct=hit.sum(),lost=(was&~hit).sum(),gained=(hit&~was).sum())
    for key in ("logp","margin","vs_one"):
        t = z[key][ix]
        out[key] = t.mean()
        out["delta_"+key] = (t-base[key][ix]).mean()
        out["min_"+key] = t.min()
    return out


def branches(net,x,owner,start):
    for i in range(start,net.L):
        net.layer(i)
        pos = torch.full_like(owner,net.cache[i][0].shape[1])
        x = torch.cat([sum(net.attention(i,t,q,sub=r)) for t,q,r in
                       zip(x.split(768),pos.split(768),owner.split(768))])
        x = torch.cat([t+net.mlp(t) for t in x.split(1536)])
    return x


def restore(net,ys,hs,end,truth):
    # The live deletion branch supplies ALL prefix K,V after the replacement.
    native,y = ys[0,A],ys[1,A]
    clean,h = hs[0,A],hs[1,A]
    u = span(torch.from_numpy(p.centroids(clean.double().numpy())))
    other = np.roll(A,8)
    check(np.all(Y[other]!=Y[A]),"label mismatch")
    dy = native-y
    gen = torch.Generator().manual_seed(SEED+ord(net.name))
    t = torch.randn(dy.shape,generator=gen,dtype=torch.float64)
    v = F.normalize(dy.double())
    noise = (F.normalize(t-(t*v).sum(1,keepdim=True)*v)*dy.double().norm(dim=1,keepdim=True)).float()
    err = (noise.norm(dim=1)/dy.norm(dim=1)-1).abs().max().item()
    dot = F.cosine_similarity(noise,dy).abs().max().item()
    check(max(err,dot)<2e-6,"R1 control")
    edits = {"R1":native,"R1_wrong":native[other],"R1_orth":y+noise}
    net.layer(23)
    trial = torch.cat(list(edits.values()))
    edits = dict(zip(edits,(trial+net.mlp(trial)).chunk(3)))
    for key,b in [("R2",clean),("R2_wrong",clean[other])]:
        patch = h+project((b.double()-h.double()),u).float()
        d = (patch-h).double()
        check(max((d-project(d,u)).abs().max(),project((patch-b).double(),u).abs().max())<1e-5,key)
        edits[key] = patch
    edits["replay"] = h
    x = branches(net,torch.cat(list(edits.values())),end[A].repeat(len(edits)),24)
    z = outcomes(net,x,truth[A].repeat(len(edits)))
    return dict(control_cos=dot,control_norm_error=err,mismatch=other,rank=len(u),
                trials={k:{m:t.reshape(-1,len(A))[j] for m,t in z.items()} for j,k in enumerate(edits)})


def coefficients(net,x,y,a,m):
    # Split the finite SwiGLU difference by averaging both replacement orders.
    norm = net.get(net.prefix+"post_attention_layernorm.weight").float()
    z = net.norm(torch.cat([x,y]),norm)
    s,t = F.silu(net.linear(z,"gate","")).chunk(2)
    b,c = net.linear(z,"up","").chunk(2)
    g = w.opposition(m,net.linear(s*b,"down",""),a)
    direction = F.linear(a,net.weights["down"][0].T)/a.square().sum(1,keepdim=True)
    value = (direction*((s+t)*.5)*(c-b)).sum(1,keepdim=True)
    gate = (direction*((b+c)*.5)*(t-s)).sum(1,keepdim=True)
    return g,value,gate


def surgery(net,data,ref):
    small = net.name=="Q"
    peak = 20 if small else 23
    bands = [(0,7),(8,15),(16,19),(20,23)] if small else [(0,11),(12,22),(23,27)]
    all_layers = set(range(net.L))
    schedules = {"native":set(),"delete":all_layers}
    for lo,hi in bands:
        band = set(range(lo,hi+1))
        schedules[f"omit_{lo}_{hi}"] = band
        schedules[f"restore_{lo}_{hi}"] = all_layers-band
    schedules.update(value=all_layers,gate=all_layers,operands=all_layers)
    ids,end,path,pos = w.prefixes(data["ids"]["digit"])
    check(torch.all(pos[end]==5) and torch.all(ids[end]==220),"prefix scope")
    n,r = len(ids),len(schedules)
    route = (path[None]+torch.arange(r)[:,None,None]*n).flatten(0,1)
    read = end+torch.arange(r)[:,None]*n
    prefix = torch.where(pos<4)[0]
    src = (prefix+torch.arange(r)[:,None]*n).flatten()
    x = net.head[ids].repeat(r,1)
    trace,lens,closure = [],[],[]
    truth = torch.tensor(net.digits)[Y]
    net.cache = {}
    for i in range(net.L):
        net.layer(i)
        _,a = net.attention(i,x,pos.repeat(r),route,read[1])
        y = x+a
        m = torch.cat([net.mlp(b) for b in y.split(1536)])
        g,v,t = coefficients(net,x[src],y[src],a[src],m[src])
        closure.append((g-v-t).abs().max().item())
        check(closure[-1]<.0002,closure[-1])
        active = torch.tensor([i in layers for layers in schedules.values()])[:,None,None]
        scale = g.clamp_max(0).view(r,-1,1).clone()
        for j,b in [(-3,v),(-2,t)]:
            scale[j] = (b*(g<0)).view(r,-1,1)[j]
        scale[-1][(pos[prefix]!=0)&(pos[prefix]!=3)] = 0
        x = y+m
        x[src] -= (active*scale).reshape(-1,1)*a[src]
        # Preserve every native local coefficient on the seven Q-changing prompts.
        nodes = path[FOCUS,:4]
        loc = torch.searchsorted(prefix,nodes.contiguous())
        q = g[loc].clamp_max(0)*a[nodes]
        contrast = net.head[truth[FOCUS]]-net.head[ONE]
        trace.append(dict(g=g[loc,0].numpy(),value=v[loc,0].numpy(),gate=t[loc,0].numpy(),
                          q_norm=q.norm(dim=-1).numpy(),q_true_minus_one=(q*contrast[:,None]).sum(-1).numpy()))
        if i==peak:
            ys,hs = y[read],x[read]
        if small:
            lens.append(x[read[:2,S]])
    z = outcomes(net,x[read.flatten()],truth.repeat(r))
    raw = {key:{k:v.reshape(r,-1)[j] for k,v in z.items()} for j,key in enumerate(schedules)}
    base = raw["native"]
    old = ref["E4"]["scopes"]["prefix_only"]
    check(np.array_equal(base["top"],ref["native"]["digit"]["top"]) and
          np.array_equal(raw["delete"]["top"],old["top"][0]),"W13 replay")
    err = abs(raw["delete"]["logp"]-base["logp"]-old["delta_logp"][0]).max()
    check(err<.005,err)
    panels = {}
    for label,ix in dict(**PANELS,focus=np.array(FOCUS)).items():
        rows = panels[label] = {}
        for j,(key,t) in enumerate(raw.items()):
            row = rows[key] = summarize(t,base,ix,truth.numpy())
            if label!="focus":
                for tag,states in [("y",ys),("h",hs)]:
                    row[tag] = p.unique(states[j,ix].double().numpy(),
                                        "ADD" if label=="ADD" else "SUB_DISJOINT_MULTI")
    out = dict(peak=peak,raw=raw,panels=panels,layers={k:sorted(a) for k,a in schedules.items()},
               native_focus_trace=trace,closure=closure,replay_error=err)
    if small:
        lens_z = outcomes(net,torch.stack(lens).flatten(0,2),truth[S].repeat(net.L*2))
        out["lens"] = {k:v.reshape(net.L,2,len(S)) for k,v in lens_z.items()}
        flips = []
        tok = w8.tokenizers.Tokenizer.from_file(data["path"]+"/tokenizer.json")
        for i in S:
            old,new = [int(raw[k]["top"][i]) for k in ("native","delete")]
            if old==new:
                continue
            a,b = p.PAIRS[i]
            flips.append(dict(index=i,prompt=p.DIGIT[i],true=Y[i],before=tok.decode([old]),
                              after=tok.decode([new]),before_id=old,after_id=new,
                              gained=new==truth[i].item(),lost=old==truth[i].item(),
                              matches=[k for k,v in dict(a=a,b=b,plus=a+b,low=a-b-1,high=a-b+1).items()
                                       if str(v)==tok.decode([old])]))
        out["flips"] = flips
    else:
        res = out["E2"] = restore(net,ys,hs,torch.arange(len(Y)),truth)
        check(np.array_equal(res["trials"]["replay"]["top"],raw["delete"]["top"][A]),"live replay")
        lost = (base["top"][A]==truth.numpy()[A])&(raw["delete"]["top"][A]!=truth.numpy()[A])
        for k,t in res["trials"].items():
            t["stats"] = summarize(t,base,A,truth.numpy())
            t["stats"]["rescued"] = (lost&(t["top"]==truth.numpy()[A])).sum()
    return out


def qr(rows):
    q,r = torch.linalg.qr(rows.T,mode="reduced")
    check(r.diag().abs().min()>1e-9 and
          (q.T@q-torch.eye(len(rows))).abs().max()<1e-12,"QR")
    return q.T


def spaces(net,data,tok):
    forms = {pre+s:tok.encode(pre+s,add_special_tokens=False).ids
             for pre in (""," ") for s in list(map(str,range(10)))+p.WORDS}
    d = data["answer"]
    bare = [forms[s][0] for s in p.WORDS]
    words = data["word"]+bare
    for j,s in enumerate(p.WORDS):
        check(forms[str(j)]==[d[j]] and forms[" "+str(j)]==[220,d[j]] and
              forms[s]==[bare[j]] and forms[" "+s]==[words[j]],"tokenization")
    head = net.head[d+words].double()
    effective = head*net.last.double()
    u = {k:qr(b) for k,b in dict(digit=head[:10],word=head[10:],both=head,
                                  joint=torch.cat([head,effective])).items()}
    return dict(forms=forms,digit=d,word=words,ranks={k:len(b) for k,b in u.items()}),u,head,effective


def split(delta,u,head,effective,gen):
    d = delta.double()
    pieces = {k:project(d,v) for k,v in u.items()}
    perp = d-pieces["both"]
    strict = d-pieces.pop("joint")
    pieces.update(perp=perp,strict=strict)
    # One random direction per swap, shared across gain, matched to full energy.
    z = torch.randn(d.shape,generator=gen,dtype=torch.float64)
    z -= project(z,u["joint"])
    unit = F.normalize(strict)
    z = F.normalize(z-(z*unit).sum(1,keepdim=True)*unit)
    noise = z*d.norm(dim=1,keepdim=True)
    sq = d.square().sum(1)
    energy = {k:b.square().sum(1) for k,b in pieces.items()}
    detail = dict(total=sq.numpy(),fractions={k:(v/sq).numpy() for k,v in energy.items()},
                  pooled={k:(v.sum()/sq.sum()).item() for k,v in energy.items()})
    check((perp@head.T).abs().max()<1e-10 and (strict@effective.T).abs().max()<1e-10 and
          ((energy["both"]+energy["perp"])/sq-1).abs().max()<1e-12,"split")
    detail["errors"] = dict(raw=(perp@head.T).abs().max().item(),
        weighted=(strict@effective.T).abs().max().item(),
        raw_fp32=(perp.float().double()@head.T).abs().max().item(),
        weighted_fp32=(strict.float().double()@effective.T).abs().max().item(),
        norm=(noise.float().norm(dim=1)/d.float().norm(dim=1)-1).abs().max().item(),
        cos=F.cosine_similarity(noise.float(),d.float()).abs().max().item(),
        orth=(z.float().double()@u["joint"].T).abs().max().item())
    check(max(detail["errors"].values())<2e-5,detail)
    return dict(full=d.float(),control=noise.float(),**{k:t.float() for k,t in pieces.items()}),detail


def counts(top,truth):
    return {label:int((top[ix]==truth[ix]).sum()) for label,ix in PANELS.items()}


def patch_scores(net,states,ids):
    # Max and selected scores from the same unrestricted vocabulary product.
    top,select = [],[]
    for b in states.split(768):
        z = F.linear(net.exit(b),net.head)
        top.append(z.argmax(1))
        select.append(z[:,ids].double())
        del z
    return torch.cat(top).numpy(),torch.cat(select).numpy()


def measure(top,z,base,swaps,code,word):
    owners,src,tgt,wrong = swaps
    hit = top==code[tgt]
    clean = base[0][owners]==code[src]
    off = 10*int(word)
    shift = z-base[1][owners]
    j = np.arange(len(tgt))
    diff = shift[j,off+tgt]-shift[j,off+src]
    return dict(n=len(src),eligible=clean.sum(),top=top,hits=hit.sum(),from_correct=(hit&clean).sum(),
                new=(hit&(base[0][owners]!=top)).sum(),wrong=(top[wrong]==code[tgt]).sum(),
                opposite=(top==base[2][tgt]).sum(),margin=diff.mean(),margins=diff)


def native_cache(net,rows):
    """Build one trie, then save the unpadded prefix KV for each length."""
    ids,end,path,pos = w.prefixes(rows)
    x = net.head[ids]
    cloud,cache = {},{}
    for i in range(net.L):
        net.layer(i)
        _,a = net.attention(i,x,pos,path,end[:1])
        if i>=24:
            # Gather all prefixes by equal length. Only K and V are needed here.
            z = net.norm(x,net.get(net.prefix+"input_layernorm.weight").float())
            k = net.linear(z,"k","").reshape(len(x),net.kv,net.dim)
            left,right = k.chunk(2,-1)
            phase = torch.outer(pos.float(),net.freq)[:,None]
            c,s = phase.cos(),phase.sin()
            k = torch.cat([left*c-right*s,left*s+right*c],-1)
            v = net.linear(z,"v","").reshape_as(k)
            cache[i] = k[path[end,:-1]],v[path[end,:-1]]
        y = x+a
        x = y+torch.cat([net.mlp(b) for b in y.split(1536)])
        if i==23:
            cloud["h23"] = x[end]
        if i==27:
            cloud.update(y27=y[end],h27=x[end])
    return cloud,cache,pos[end]


def fixed_swaps(ix):
    owners = np.repeat(ix[np.isin(Y[ix],p.SHARED)],2)
    src = Y[owners]
    tgt = 2+(src-2+np.tile([2,-2],len(src)//2))%7
    return owners,src,tgt,np.arange(len(src))^1


def contrast(x,swaps,op):
    _,src,tgt,_ = swaps
    if op=="ADD":
        v = p.centroids(x.double().numpy())
    else:
        z = p.residual(x[S].double().numpy(),"SUB_DISJOINT_MULTI")
        v = np.stack([z[Y[S]==k].mean(0) for k in p.SHARED])
    return torch.from_numpy(v[tgt-2]-v[src-2])


def suffix(net,cloud,cache,length,states,owners):
    # Clean sentinels share the same suffix kernels as the counterfactuals.
    x = torch.cat([cloud["h23"]]+states)
    owner = torch.cat([torch.arange(len(length))]+owners)
    out = torch.empty_like(x)
    for size in torch.unique(length):
        ix = torch.where(length[owner]==size)[0]
        net.cache = {i:tuple(v[:,:size] for v in pair) for i,pair in cache.items()}
        out[ix] = branches(net,x[ix],owner[ix],24)
    return out


def prompts():
    rows = {"D":p.DIGIT,"W":p.TEMPLATES["examples"]}
    lead = ('Digit: 10 + 10 = "20"\nWord: 10 + 10 = "twenty"\n'
            'Digit: 20 - 10 = "10"\nWord: 20 - 10 = "ten"\n')
    for k,kind,unit,tag in [("D","a single digit","one numeral","Digit"),
                            ("W","a single English word","one English word","Word")]:
        a = "10 + 10 = 20 (twenty)\n20 - 10 = 10 (ten)\nWrite the answer as "+kind+".\n"
        b = lead+"Return the result using "+unit+".\n"+tag+": "
        rows["A"+k] = [a+s[:-3]+"\n"+tag+': "' for s in p.DIGIT]
        rows["B"+k] = [b+s[:-1]+' "' for s in p.DIGIT]
    return rows


def scalpel(net,data,tok,spaces_,ref):
    audit,u,head,effective = spaces_
    gen = torch.Generator().manual_seed(SEED+100*ord(net.name))
    enc = lambda s:tok.encode(s,add_special_tokens=False).ids
    rows,lookup,codes = [],{},{}
    for key,texts in prompts().items():
        code = codes[key] = np.array(data["answer"] if key.endswith("D") else
                                    data["word"] if key=="W" else audit["word"][10:])
        lookup[key] = np.arange(len(Y))+len(rows)
        for text in texts:
            ids = enc(text)
            for k in range(10):
                suffix_ = str(k) if key.endswith("D") else (" " if key=="W" else "")+p.WORDS[k]
                check(enc(text+suffix_)==ids+[code[k]],(text,k))
            rows.append(ids)
    cloud,cache,length = native_cache(net,rows)
    all_ids = data["answer"]+audit["word"]
    top,z = patch_scores(net,cloud["h27"],all_ids)
    base,baseline = {},{}
    for key,ix in lookup.items():
        offset = 10 if len(key)==1 else 20
        other = np.array(all_ids[offset:offset+10]) if key.endswith("D") else codes["D"]
        base[key] = top[ix],np.c_[z[ix,:10],z[ix,offset:offset+10]],other
        stats = counts(top[ix],codes[key][Y])
        baseline[key] = dict(correct=stats,top=top[ix],last=rows[ix[0]][-1],length=int(length[ix[0]])+1)
        if len(key)==1:
            check(np.array_equal(top[ix],ref["native"]["word" if key=="W" else "digit"]["top"]),key)
        else:
            check(stats["ADD"]>=34 and stats["SUB"]>=28,(key,stats))
    w8.status(f"{net.name} baseline {[(k,v['correct']) for k,v in baseline.items()]}")
    plans = [("D","D","ADD","SUB"),("D","W","ADD","SUB"),
             ("D","W","ADD","ADD"),("W","D","ADD","SUB")]
    for t in "AB":
        for a,b in ("DW","WD"):
            for op in PANELS:
                plans.append((t+a,t+b,op,op))
    result,queue = {},{tag:[] for tag in cloud}
    for donor,recipient,op,panel in plans:
        fixed = len(donor)>1
        name = f"{donor}_{op}_to_{recipient}_{panel}"
        row = result[name] = {}
        swaps = (fixed_swaps if fixed else p.swaps)(PANELS[panel])
        owner = torch.from_numpy(lookup[recipient][swaps[0]])
        delta = contrast(cloud["h23"][lookup[donor]],swaps,op)
        pieces,row["energy"] = split(delta,u,head,effective,gen)
        for tag in (["h23"] if fixed else cloud):
            for gain in (GAINS if fixed else [1.]):
                dst = row.setdefault(tag,{})[str(gain)] = {}
                for mode,t in pieces.items():
                    if fixed and mode not in ("full","both","perp","control"):
                        continue
                    if tag=="h27" and mode not in ("full","both","perp","strict"):
                        continue
                    queue[tag].append((cloud[tag][owner]+gain*t,owner,dst,mode,recipient,swaps))
    end = len(rows)
    for tag,batch in queue.items():
        states,owners = zip(*[(r[0],r[1]) for r in batch])
        offset = 0
        if tag=="h23":
            x = suffix(net,cloud,cache,length,list(states),list(owners))
            offset = end
        else:
            x = torch.cat(states)
            if tag=="y27":
                net.layer(27)
                x = torch.cat([t+net.mlp(t) for t in x.split(1536)])
        pred,score = patch_scores(net,x,all_ids)
        if tag=="h23":
            err = abs(z-score[:end]).max()
            check(np.array_equal(top,pred[:end]) and err<.005,("replay",err))
        for _,owner,dst,mode,key,swaps in batch:
            sl = slice(offset,offset+len(owner))
            start = 10 if len(key)==1 else 20
            logits = np.c_[score[sl,:10],score[sl,start:start+10]]
            dst[mode] = measure(pred[sl],logits,base[key],swaps,codes[key],key.endswith("W"))
            offset += len(owner)
        check(offset==len(pred),"index")
        w8.status(f"{net.name} {tag} {offset}")
    return dict(native=baseline,ids=rows,replay_error=err,tests=result)


@torch.inference_mode()
def model(name):
    data = p.pin(name)
    ref = REF["models"][name]
    tok = w8.tokenizers.Tokenizer.from_file(data["path"]+"/tokenizer.json")
    with w8.safetensors.safe_open(w8.PATHS[name]/"model.safetensors",framework="pt",device="cpu") as f:
        net = p.Decoder(name,f.get_tensor,data)
        check(net.cfg["tie_word_embeddings"] and "lm_head.weight" not in f.keys(),"tie")
        subspaces = spaces(net,data,tok)
        result = dict(path=data["path"],hashes=data["hashes"],tie=True,linf=0,spaces=subspaces[0])
        w8.status(name+" pinned")
        result["q"] = surgery(net,data,ref)
        w8.status(name+" q complete")
        if name!="Q":
            result["E1"] = scalpel(net,data,tok,subspaces,ref)
    return result


def main():
    check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))),"AST")
    out = dict(script_sha256=w.sha(SCRIPT),prior_sha256=w.sha(PRIOR),prior_script=w.sha(SOURCE),
               seed=SEED,pairs=p.PAIRS,targets=Y,panels=PANELS,focus=FOCUS,prompts=prompts(),
               gains=GAINS,swaps={k:p.swaps(v) for k,v in PANELS.items()},
               fixed_swaps={k:fixed_swaps(v) for k,v in PANELS.items()},models={})
    for name in "QBI":
        out["models"][name] = model(name)
    (ROOT/"w14a_results.json").write_text(json.dumps(out,default=w.w10.w9.json_value,sort_keys=True,
                                         separators=(",",":"),allow_nan=False)+"\n")
    w8.status("W14-A complete")


if __name__=="__main__":
    main()
