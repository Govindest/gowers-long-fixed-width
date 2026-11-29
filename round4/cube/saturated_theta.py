"""Search a bounded family of one-edge extensions of tight width-five thetas."""

import json
from math import sqrt
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

STATE = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(STATE / "round2/cycle-automaton"))
from tree_sat import encode_bipartite

SOLVER = Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical"


def theta(lengths):
    graph = []
    parity = {0:0,1:0}
    pointer = 2
    for l in lengths:
        chain = [0]+list(range(pointer,pointer+l-1))+[1]
        pointer += l-1
        parity.update({p:i%2 for i,p in enumerate(chain)})
        graph += list(zip(chain,chain[1:]))
    return graph,parity


def solve(graph,parity,strict_constraint=None):
    rows,cols = [v for v in parity if parity[v]==0],[v for v in parity if parity[v]==1]
    edges = [(rows.index(u),cols.index(v)) if parity[u]==0 else
             (rows.index(v),cols.index(u)) for u,v in graph]
    formula,decode,*_ = encode_bipartite(len(rows),len(cols),edges,width=5)
    if strict_constraint is not None:
        color, weights = strict_constraint
        for mask in range(1<<len(edges)):
            if sum(w for index,w in enumerate(weights) if mask>>index&1)*5 == sum(weights):
                formula.require(*[-(5*i+color+1) if mask>>i&1 else 5*i+color+1
                                  for i in range(len(edges))])
    with TemporaryDirectory() as temp:
        f=Path(temp)/'shape.cnf'
        f.write_text(formula.dimacs())
        run=subprocess.run([str(SOLVER),'-q','-t','5',str(f)],text=True,
                           capture_output=True,timeout=9)
    status={0:'unknown',10:'SAT',20:'UNSAT'}[run.returncode]
    if run.returncode==10:
        model={int(v) for line in run.stdout.splitlines() if line.startswith('v ')
              for v in line[2:].split()}
        assert all(any(v in model for v in c) for c in formula.clauses)
        return status,decode(model)
    return status,None


def main():
    # Weights proportional to the product of the positive Perron masses
    # at the endpoints, along each of the three paths.
    templates = {
        (4,4,4): (3,2,2,3)*3,
        (2,6,6): (8,8)+(6,3,2,2,3,6)*2
    }
    for lengths,weights in templates.items():
        graph,parity=theta(lengths)
        data={}
        for index in range(5):
            status,witness=solve(graph,parity,(index,weights))
            data[index]=(status,witness)
            if witness is not None:
                print('STRICT COLOR',lengths,index,witness,flush=True)
                return
        print(lengths,'color checks',data,flush=True)
        data={}
        for v in sorted(parity):
            pointer=len(parity)
            status,witness=solve(graph+[(v,pointer)],parity|{pointer:1-parity[v]})
            data[v]=(status,witness)
            if witness is not None:
                print('STRICT LEAF',lengths,v,witness,flush=True)
                return
        print(lengths,'leaf checks',data,flush=True)
        # Also check inserting a previously missing edge between
        # existing vertices. A newly connected path always starts with
        # either such an edge or one of the single-leaf extensions above.
        data={}
        used={frozenset(pair) for pair in graph}
        for u in parity:
            if parity[u]!=0:
                continue
            for v in parity:
                if parity[v]!=1 or frozenset((u,v)) in used:
                    continue
                status,witness=solve(graph+[(u,v)],parity)
                data[u,v]=(status,witness)
                if witness is not None:
                    print('STRICT CHORD',lengths,u,v,witness,flush=True)
                    return
        print(lengths,'chord checks',data,flush=True)


if __name__=='__main__':
    main()
