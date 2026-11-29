"""Screen width-five connected bipartite shapes with two cycle branches."""
from collections import Counter
from itertools import combinations_with_replacement
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
from tree_sat import encode_bipartite


def dumbbell(first, second, distance):
    size = first+second+distance-1
    edges = {(i,(i+1)%first) for i in range(first)}
    edges |= {(j,first+(j-first+1)%second) for j in range(first,first+second)}
    bridge = [0,*range(first+second,size),first]
    edges |= set(zip(bridge,bridge[1:]))
    adjacent = [set() for _ in range(size)]
    for a,b in edges:
        adjacent[a].add(b)
        adjacent[b].add(a)
    axis = {0:0}
    layer = [0]
    while layer:
        u=layer.pop()
        for v in adjacent[u]:
            if v not in axis:
                axis[v]=1-axis[u]
                layer.append(v)
            assert axis[v] != axis[u]
    row={i:j for j,i in enumerate(i for i in range(size) if axis[i]==0)}
    col={i:j for j,i in enumerate(i for i in range(size) if axis[i]==1)}
    places=[(row[a],col[b]) if a in row else (row[b],col[a]) for a,b in sorted(edges)]
    return len(row),len(col),places


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--solver",default=str(Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical"))
    a=p.parse_args()
    for u,v in combinations_with_replacement((4,6,8),2):
        for distance in range(1,6):
            b,c,edges=dumbbell(u,v,distance)
            f,decode,b,c,m=encode_bipartite(b,c,edges,width=5)
            with tempfile.TemporaryDirectory(prefix="gowers-dumbbell-") as dir:
                filename=Path(dir)/"graph.cnf"
                filename.write_text(f.dimacs())
                run=subprocess.run([a.solver,"-q","-t","3",filename],capture_output=True,text=True,timeout=8)
            status={0:"unknown",10:"SAT",20:"UNSAT"}.get(run.returncode)
            if status is None:
                raise RuntimeError(run.stderr)
            result={"cycles":[u,v],"distance":distance,"widths":[5,b,c],"edges":m,"status":status}
            if status=="SAT":
                model={int(v) for line in run.stdout.splitlines() if line.startswith("v ") for v in line[2:].split()}
                assert all(any(lit in model for lit in clause) for clause in f.clauses)
                result["witness"]=decode(model)
            print(json.dumps(result),flush=True)

if __name__=="__main__":
    main()
