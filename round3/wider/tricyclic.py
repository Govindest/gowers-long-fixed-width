"""Bounded exact CNF screen of subdivisions of cubic kernels on four vertices."""
from collections import Counter
from itertools import combinations,permutations,product
from pathlib import Path
import argparse,json,subprocess,tempfile
from bicyclic import encode

pairs=[(i,j) for i in range(4) for j in range(i,4)]
perms=list(permutations(range(4)))

def keys(edges):
    return [tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in edges)) for p in perms]

def connected(edges):
    reached={0}
    for _ in range(4):
        reached.update(w for a,b in edges for v,w in ((a,b),(b,a)) if v in reached)
    return len(reached)==4

def all_kernels(chosen=(),degrees=(0,0,0,0),prev=0):
    if len(chosen)==6:
        if connected(chosen) and chosen==min(keys(chosen)):
            yield chosen
        return
    for u in range(prev,len(pairs)):
        a,b=pairs[u];ds=list(degrees);ds[a]+=1;ds[b]+=1
        if ds[a]<=3 and ds[b]<=3:
            yield from all_kernels(chosen+((a,b),),tuple(ds),u)

def compose(total,least):
    if not least:
        if total==0: yield ()
        return
    x,*tail=least
    for d in range(x,total-sum(tail)+1):
        for t in compose(total-d,tail):
            yield d,*t

def checks(k,ls):
    if len(set(e for e,d in zip(k,ls) if d==1))!=sum(d==1 for d in ls):
        return False
    for p in perms:
        order=tuple(sorted((tuple(sorted((p[a],p[b]))),d) for (a,b),d in zip(k,ls)))
        if tuple(e for e,d in order)==k and tuple(d for e,d in order)<ls:
            return False
    for i,(a,b) in enumerate(k):
        other=[(e,d) for j,(e,d) in enumerate(zip(k,ls)) if j!=i]
        if a==b:
            other=[(e,d) for e,d in other if a not in e]
        if connected([e for e,d in other]) and sum(d for e,d in other)<12:
            return False
        if a==b and sum(d for e,d in other)<12:
            return False
    return True

def shape(k,ls):
    out=[]
    n=4
    for (a,b),d in zip(k,ls):
        arr=[a,*range(n,n+d-1),b]
        n+=d-1
        out+=list(zip(arr,arr[1:]))
    return out

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--edges',type=int,default=16)
    p.add_argument('--timeout',type=int,default=1)
    p.add_argument('--solver',default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical'))
    args=p.parse_args()
    table=list(sorted(set(all_kernels())))
    for n in range(1,args.edges+1):
        res=Counter()
        for k in table:
            for ls in compose(n,[4 if a==b else 1 for a,b in k]):
                if not checks(k,ls):
                    continue
                edges=shape(k,ls)
                try:
                    f,decode,b,c,m=encode(edges)
                except AssertionError:
                    res['non-bipartite']+=1
                    continue
                with tempfile.TemporaryDirectory(prefix='gowers-tricyclic-') as dest:
                    path=Path(dest)/'graph.cnf';path.write_text(f.dimacs())
                    run=subprocess.run([args.solver,'-q','-t',str(args.timeout),path],capture_output=True,text=True,timeout=8)
                status={0:'unknown',10:'SAT',20:'UNSAT'}.get(run.returncode)
                assert status is not None,run.stderr
                res[status]+=1
                if status=='SAT':
                    model={int(v) for l in run.stdout.splitlines() if l.startswith('v ') for v in l[2:].split()}
                    assert all(any(lit in model for lit in c) for c in f.clauses)
                    print(json.dumps({'edges':n,'kernel':k,'lengths':ls,'widths':[5,b,c],'witness':decode(model)}),flush=True)
                    return
        print(json.dumps({'edges':n,'counts':res}),flush=True)

if __name__=='__main__': main()
