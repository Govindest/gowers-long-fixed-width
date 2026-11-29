"""Bounded search for a fifth-label bridge between tight width-four components."""

from itertools import combinations_with_replacement
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

STATE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(STATE / "round2/cycle-automaton"))
from tree_sat import encode_bipartite

SOLVER = Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical"


def base(shape):
    if shape == "star":
        return [(0, i) for i in range(4)]
    if shape == "cycle":
        return [(u, v) for u in range(2) for v in range(2)]
    if shape == "double2":
        return [(0,0),(1,0),(0,1),(0,2),(1,3),(1,4)]
    if shape == "double4":
        return [(0,0),(1,0),(1,1),(2,1),(0,2),(0,3),(2,4),(2,5)]
    if shape == "trip222":
        return [(0,i) for i in range(3)] + [(i+1,i) for i in range(3)]
    if shape == "trip133":
        return [(0,0),(0,1),(1,1),(1,2),(0,3),(2,3),(2,4)]
    raise ValueError(shape)


def solve(edges, label):
    rows, cols = (max(e[axis] for e in edges)+1 for axis in (0, 1))
    formula, decode, *_ = encode_bipartite(rows, cols, edges, width=5)
    # All edges except the bridge use the same four old labels.
    for i in range(len(edges)-1):
        formula.require(-(5*i + label + 1))
    formula.require(5*(len(edges)-1) + label + 1)
    with TemporaryDirectory() as directory:
        cnf = Path(directory)/"shape.cnf"
        cnf.write_text(formula.dimacs())
        process = subprocess.run([str(SOLVER),"-q","-t","2",str(cnf)],
                                 text=True,capture_output=True,timeout=6)
    if process.returncode == 10:
        model = {int(v) for line in process.stdout.splitlines() if line.startswith("v ")
                 for v in line[2:].split()}
        assert all(any(lit in model for lit in clause) for clause in formula.clauses)
        return decode(model)
    assert process.returncode == 20, process.returncode


def choices(shape):
    edges = base(shape)
    yield edges
    transpose = [(z,y) for y,z in edges]
    if sorted(transpose) != sorted(edges):
        yield transpose


def screen(shapes):
    for one,two in combinations_with_replacement(shapes,2):
        count = 0
        for first in choices(one):
            for second in choices(two):
                b,c = (max(e[axis] for e in first)+1 for axis in (0,1))
                graph = first + [(y+b,z+c) for y,z in second]
                for row in range(b):
                    for col in sorted({z+c for _,z in second}):
                        for label in range(3):
                            # Reversing all rank orders covers labels 3 and 4.
                            result = solve(graph + [(row,col)], label)
                            if result:
                                print("FOUND",one,two,graph, row,col,label,result,flush=True)
                                return
                            count += 1
        print(one,two,count,flush=True)


if __name__ == "__main__":
    screen(["star","cycle","double2","double4","trip222","trip133"])
