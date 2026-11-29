"""Test width-five 2-core topologies beyond earlier dumbbells."""
from pathlib import Path
from itertools import combinations_with_replacement, product
from collections import Counter
import argparse,json,sys,subprocess,tempfile
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'round2/cycle-automaton'))
from tree_sat import encode_bipartite

def theta(lengths):
    edges=[]
    h=2
    for d in lengths:
        p=[0,*range(h,h+d-1),1]
        h+=d-1
        edges += list(zip(p,p[1:]))
    return edges

def three_circuits(lengths,distances,offset):
    edges=[]
    h=0
    starts=[0,lengths[0],lengths[0]+lengths[1]]
    for s,d in zip(starts,lengths):
        c=list(range(s,s+d))
        edges+=list(zip(c,c[1:]+c[:1]))
        h+=d
    for a,b,d in zip((0,starts[1]+offset),starts[1:],distances):
        p=[a,*range(h,h+d-1),b]
        h+=d-1
        edges+=list(zip(p,p[1:]))
    return edges

def encode(edges):
    h=max(max(e) for e in edges)+1
    adjacent=[[] for _ in range(h)]
    for a,b in edges:
        adjacent[a].append(b); adjacent[b].append(a)
    groups={0:0}; queue=[0]
    while queue:
        a=queue.pop()
        for b in adjacent[a]:
            if b not in groups:
                groups[b]=1-groups[a];queue.append(b)
            assert groups[b]!=groups[a]
    y={v:j for j,v in enumerate(v for v in range(h) if groups[v]==0)}
    z={v:j for j,v in enumerate(v for v in range(h) if groups[v]==1)}
    pairs=[(y[a],z[b]) if a in y else (y[b],z[a]) for a,b in edges]
    return encode_bipartite(len(y),len(z),pairs,width=5)

def candidates(kind,max_edges):
    if kind=='theta':
        for lengths in combinations_with_replacement(range(1,max_edges),3):
            if sum(lengths)>max_edges or lengths[1]==1 or len(set(d%2 for d in lengths))!=1: continue
            yield lengths,theta(lengths)
    else:
        for lengths in product((4,6),repeat=3):
            for distances in product(range(1,7),repeat=2):
                if sum(lengths)+sum(distances)>max_edges: continue
                for offset in range(1,min(3,lengths[1]//2+1)):
                    yield (lengths,distances,offset),three_circuits(lengths,distances,offset)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=('theta','three'))
    p.add_argument('--limit',type=int,default=16)
    p.add_argument('--timeout',type=int,default=2)
    p.add_argument('--solver',default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical'))
    a=p.parse_args()
    for labels,edges in candidates(a.kind,a.limit):
        f,decode,b,c,m=encode(edges)
        with tempfile.TemporaryDirectory(prefix='gowers-bicyclic-') as dest:
            filename=Path(dest)/'graph.cnf'
            filename.write_text(f.dimacs())
            run=subprocess.run([a.solver,'-q','-t',str(a.timeout),filename],capture_output=True,text=True,timeout=a.timeout+8)
        status={0:'unknown',10:'SAT',20:'UNSAT'}.get(run.returncode)
        assert status is not None,run.stderr
        record={'shape':a.kind,'parameters':labels,'widths':[5,b,c],'edges':m,'status':status}
        if status=='SAT':
            model={int(v) for line in run.stdout.splitlines() if line.startswith('v ') for v in line[2:].split()}
            assert all(any(lit in model for lit in clause) for clause in f.clauses)
            record['witness']=decode(model)
        print(json.dumps(record),flush=True)

if __name__=='__main__': main()
