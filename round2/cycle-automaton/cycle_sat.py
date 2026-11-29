"""SAT screen for chronological two-increasing colored cycles at width four."""

import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile


class Formula:
    def __init__(self):
        self.variables = 0
        self.clauses = []

    def variable(self):
        self.variables += 1
        return self.variables

    def require(self, *literals):
        if True in (v for v in literals if isinstance(v, bool)):
            return
        self.clauses.append(tuple(v for v in literals if not isinstance(v, bool)))

    def order(self, n):
        table = {(i, j): self.variable() for i, j in itertools.combinations(range(n), 2)}
        for i, j, k in itertools.combinations(range(n), 3):
            a, b, c = table[i, j], table[j, k], table[i, k]
            self.require(-a, -b, c)
            self.require(a, b, -c)
        def precedes(i, j):
            if i == j:
                return False
            return table[i, j] if i < j else -table[j, i]
        return precedes

    def dimacs(self):
        lines = [f"p cnf {self.variables} {len(self.clauses)}"]
        lines += [" ".join(map(str, [*clause, 0])) for clause in self.clauses]
        return "\n".join(lines) + "\n"


def add_strict_majority(f, direction, coordinates):
    for a, b in itertools.combinations(coordinates, 2):
        f.require(-direction, a, b)


def cycle(half, fixed_word=None):
    size = 2 * half
    f = Formula()
    colors = [[f.variable() for _ in range(4)] for _ in range(size)]
    for idx, choices in enumerate(colors):
        f.require(*choices)
        for a, b in itertools.combinations(choices, 2):
            f.require(-a, -b)
        if fixed_word:
            f.require(choices[int(fixed_word[idx])-1])
        for offset in (1, 2):
            for label in range(4):
                f.require(-choices[label], -colors[(idx+offset)%size][label])
    yl, zl, tl = f.order(half), f.order(half), f.order(size)
    for i in range(1, half):
        f.require(yl(0,i))
    f.require(zl(half-1,0))
    place = [(((i+1)//2)%half,i//2) for i in range(size)]
    for i,j in itertools.combinations(range(size), 2):
        xij, xji = f.variable(), f.variable()
        for a,b in itertools.product(range(4),repeat=2):
            f.require(-colors[i][a],-colors[j][b],xij if a<b else -xij)
            f.require(-colors[i][a],-colors[j][b],xji if b<a else -xji)
        yi,zi = place[i]
        yj,zj = place[j]
        t = tl(i,j)
        add_strict_majority(f,t,(xij,yl(yi,yj),zl(zi,zj)))
        add_strict_majority(f,-t,(xji,yl(yj,yi),zl(zj,zi)))
    def decode(model):
        def ranks(n, order):
            return [sum(order(j,i) in model for j in range(n) if j!=i)+1 for i in range(n)]
        ys,zs,ts = ranks(half,yl),ranks(half,zl),ranks(size,tl)
        xs = [next(j+1 for j,key in enumerate(choices) if key in model) for choices in colors]
        ordered = [p for _,p in sorted(zip(ts,[(xs[i],ys[y],zs[z]) for i,(y,z) in enumerate(place)]))]
        assert len(set(ordered))==size
        assert all(sum(a<b for a,b in zip(p,q))>=2 for p,q in itertools.combinations(ordered,2))
        counts = [xs.count(i) for i in range(1,5)]
        return {"word":xs,"points":ordered,"counts":counts,
                "weighted_violation":sum(c*c for c in counts)>half*half}
    return f,decode


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--half", type=int,nargs="+")
    p.add_argument("--word", type=str)
    p.add_argument("--timeout", type=int,default=15)
    p.add_argument("--solver",default=str(Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical"))
    a = p.parse_args()
    halves = [len(a.word)//2] if a.word else a.half
    if not halves or min(halves)<2 or (a.word and (len(a.word)%2 or set(a.word)-set("1234"))):
        p.error("Give cycle half-lengths >=2 or an even color word")
    for m in halves:
        f,decoder = cycle(m,a.word)
        with tempfile.TemporaryDirectory(prefix="gowers-cycle-") as scratch:
            filename = Path(scratch)/"cycle.cnf"
            filename.write_text(f.dimacs())
            run = subprocess.run([a.solver,"-q","-t",str(a.timeout),filename],
                                 capture_output=True,text=True,timeout=a.timeout+8)
        verdict = {0:"unknown",10:"SAT",20:"UNSAT"}.get(run.returncode)
        if verdict is None:
            raise RuntimeError(run.stderr)
        result = {"half":m,"status":verdict,"variables":f.variables,"clauses":len(f.clauses)}
        if verdict=="SAT":
            model = {int(n) for line in run.stdout.splitlines() if line.startswith("v ") for n in line[2:].split()}
            assert all(any(lit in model for lit in clause) for clause in f.clauses)
            result.update(decoder(model))
        print(json.dumps(result),flush=True)
        if result.get("weighted_violation"):
            break


if __name__ == "__main__":
    main()
