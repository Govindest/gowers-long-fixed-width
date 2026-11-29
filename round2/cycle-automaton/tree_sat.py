"""Exact CNF for width-four incidence trees. The Y spine is a path."""

from collections import Counter
from itertools import combinations, product
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from cycle_sat import Formula, add_strict_majority


def shape(degrees):
    b = len(degrees)
    backbone = [(y,z) for z in range(b-1) for y in (z,z+1)]
    next_z = b-1
    degree = Counter(y for y,z in backbone)
    for y,total in enumerate(degrees):
        if total < degree[y]:
            raise ValueError("requested degree is below backbone degree")
        backbone.extend((y,z) for z in range(next_z,next_z+total-degree[y]))
        next_z += total-degree[y]
    return b,next_z,backbone


def encode(degrees):
    return encode_bipartite(*shape(degrees))


def encode_bipartite(b,c,places,width=4):
    m = len(places)
    f = Formula()
    colors = [[f.variable() for _ in range(width)] for _ in places]
    for options in colors:
        f.require(*options)
        for a,d in combinations(options,2):
            f.require(-a,-d)
    yl,zl,tl = f.order(b),f.order(c),f.order(m)
    for i,j in combinations(range(m),2):
        xij,xji = f.variable(),f.variable()
        for a,d in product(range(width),repeat=2):
            f.require(-colors[i][a],-colors[j][d],xij if a<d else -xij)
            f.require(-colors[i][a],-colors[j][d],xji if d<a else -xji)
        yi,zi = places[i]
        yj,zj = places[j]
        t=tl(i,j)
        add_strict_majority(f,t,(xij,yl(yi,yj),zl(zi,zj)))
        add_strict_majority(f,-t,(xji,yl(yj,yi),zl(zj,zi)))

    def decode(model):
        def ranks(n,lt):
            return [sum(lt(j,i) in model for j in range(n) if i!=j)+1 for i in range(n)]
        ys,zs,ts=ranks(b,yl),ranks(c,zl),ranks(m,tl)
        x=[next(j+1 for j,key in enumerate(options) if key in model) for options in colors]
        points=[p for _,p in sorted(zip(ts,[(x[i],ys[y],zs[z]) for i,(y,z) in enumerate(places)]))]
        assert len(set(points))==m
        assert all(sum(a<d for a,d in zip(p,q))>=2 for p,q in combinations(points,2))
        return points

    return f,decode,b,c,m


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("spines",nargs="+")
    ap.add_argument("--timeout",type=int,default=5)
    ap.add_argument("--solver",default=str(Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical"))
    args=ap.parse_args()
    for spine in args.spines:
        f,decode,b,c,m=encode([int(n) for n in spine])
        with tempfile.TemporaryDirectory(prefix="gowers-tree-") as dir:
            path=Path(dir)/"t.cnf"
            path.write_text(f.dimacs())
            run=subprocess.run([args.solver,"-q","-t",str(args.timeout),path],
                               capture_output=True,text=True,timeout=args.timeout+8)
        status={0:"unknown",10:"SAT",20:"UNSAT"}.get(run.returncode)
        if status is None:
            raise RuntimeError(run.stderr)
        result={"spine":spine,"widths":[4,b,c],"points":m,"status":status,
                "violates_rectangular_bound":m*m>4*b*c}
        if status=="SAT":
            model={int(v) for line in run.stdout.splitlines() if line.startswith("v ") for v in line[2:].split()}
            assert all(any(lit in model for lit in clause) for clause in f.clauses)
            result["witness"]=decode(model)
        print(json.dumps(result),flush=True)
        if status=="SAT" and result["violates_rectangular_bound"]:
            break

if __name__=="__main__":
    main()
