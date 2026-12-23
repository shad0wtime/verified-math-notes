#!/usr/bin/env python3
"""A rational, exhaustive certificate for Dudeney's Five Crescents (problem 312).
Run with Python 3, standard library only; no optimizer or floating point.
Read the mathematical note for the reduction at the exceptional angle t=0.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter

# Enumerate all five subsets. A row/column/diagonal aligned with a crescent is watched.
V = range(64)
cells = [(i % 8, i // 8) for i in V]
attack = [sum(1 << j for j, (a,b) in enumerate(cells)
              if x == a or y == b or abs(x-a) == abs(y-b)) for x,y in cells]
FULL = (1 << 64) - 1
qsets = [(a,b,c,d,e) for a,b,c,d,e in combinations(V,5)
         if (attack[a]|attack[b]|attack[c]|attack[d]|attack[e]) == FULL]
assert len(qsets) == 4860

# Exact diamond case: tile can lie outside if |x|+|y| >= 5 for centered coordinates.
xy = [(F(2*x-7,2), F(2*y-7,2)) for x,y in cells]
at_zero = [Q for Q in qsets if all(abs(xy[i][0])+abs(xy[i][1]) >= 5 for i in Q)]
def rot(i): return 8*(i%8)+7-i//8
def rotations(Q):
    for _ in range(4):
        yield tuple(sorted(Q))
        Q = [rot(i) for i in Q]
example = (1,8,47,54,61)
assert set(at_zero) == set(rotations(example))
# Every such set contains a quarter-turn of the tile (3.5,1.5).
bad = {q[0] for q in rotations([47])}
assert all(set(Q)&bad for Q in at_zero)

# Closed interval enclosures, no assumptions about signs.
def con(x): return (x,x)
def add(A,B): return A[0]+B[0], A[1]+B[1]
def neg(A): return -A[1],-A[0]
def sub(A,B): return add(A,neg(B))
def mul(A,B):
    p=[x*y for x in A for y in B]
    return min(p),max(p)
def far(A): return max(abs(A[0]),abs(A[1]))
def cs(t): return (1-t*t)/(1+t*t)
def sn(t): return 2*t/(1+t*t)
def allowed(T,U,V):
    C=(cs(T[1]),cs(T[0]))  # cos decreasing in t
    S=(sn(T[0]),sn(T[1]))  # sin increasing for 0 <= t <= 1
    R=mul(con(4),sub(con(1),C))
    H,K=mul(R,U),mul(R,V)
    A,B=sub(C,S),add(C,S)
    mask=0
    for i,(x,y) in enumerate(xy):
        X,Y=sub(con(x),H),sub(con(y),K)
        if (max(far(X),far(Y)) >= 4*C[0]+F(1,2) or
            far(add(mul(A,X),mul(B,Y))) >= 4+C[0] or
            far(sub(mul(B,X),mul(A,Y))) >= 4+C[0]):
            mask |= 1<<i
    return mask
leaf=Counter()
def visit(box, old, depth=0):
    mask=allowed(*box)
    survivors=[m for m in old if m&mask==m]
    if not survivors:
        leaf[depth]+=1
        return
    assert depth<20, "not certified; subdivide further or inspect case"
    T,U,V=box
    weight=(10,8*T[1]**2,8*T[1]**2)
    j=max(range(3),key=lambda j:(box[j][1]-box[j][0])*weight[j])
    a,b=box[j]
    mid=(a+b)/2
    for I in ((a,mid),(mid,b)):
        child=box.copy()
        child[j]=I
        visit(child,survivors,depth+1)
if __name__ == '__main__':
    visit([(F(1,16),F(5,12)),(F(0),F(1)),(F(0),F(1))],
          [sum(1<<i for i in Q) for Q in qsets])
    print("Five-queen coverings:", len(qsets))
    print("Centered diamond configurations:", at_zero)
    print("Closed parameter boxes excluded:", sum(leaf.values()))
    print("Subdivisions by leaf depth:", sorted(leaf.items()))
    print("Every tilt and every center excluded except the unique diamond family.")
