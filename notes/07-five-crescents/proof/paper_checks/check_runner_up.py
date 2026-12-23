#!/usr/bin/env python3
"""The 29-area runner-up in Dudeney's Five Crescents (problem 312).
Run with Python 3, standard library only; no optimizer or floating point.
This program certifies the second-largest area across marked boards.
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
# d >= target has the necessary (weaker) board and tile tests for L < sqrt(29/2).
L = F(380788655,100000000)
assert 0 < 2*L*L < 29
def possible(T,U,V):
    C=(cs(T[1]),cs(T[0]))
    S=(sn(T[0]),sn(T[1]))
    R=sub(con(4),mul(con(L),C))
    H,K=mul(R,U),mul(R,V)
    A,B=sub(C,S),add(C,S)
    opts=[]
    for x,y in xy:
        X,Y=sub(con(x),H),sub(con(y),K)
        G=add(mul(A,X),mul(B,Y))
        J=sub(mul(B,X),mul(A,Y))
        signed=(X,neg(X),Y,neg(Y),G,neg(G),J,neg(J))
        opts.append([i for i,pr in enumerate(signed)
                     if pr[1]>=(L*C[0]+F(1,2) if i<4 else L+C[0])])
    return opts

def width_obstruction(i,k,z):
    # z is the signed direction of tile i, opposite that of tile k.
    # 2d <= a*c+b*s <= sqrt(max(a,0)^2 + max(b,0)^2)
    sign=(-1 if z%2 else 1)
    dx=sign*((i%8)-(k%8));dy=sign*((i//8)-(k//8))
    if z<6: a,b=dx+dy-2,dy-dx
    else: a,b=dx-dy-2,dx+dy
    return max(a,0)**2+max(b,0)**2 <= 58

def survives(Q,opts):
    if any(not opts[i] for i in Q): return False
    def choose(j,selected):
        if j==len(Q): return True
        i=Q[j]
        for z in opts[i]:
            if z>=4 and any((w^1)==z and width_obstruction(i,k,z)
                           for k,w in selected):
                continue
            if choose(j+1,selected+[(i,z)]):return True
        return False
    return choose(0,[])

leaf=Counter()
def visit2(box,old,depth=0):
    opt=possible(*box)
    remaining=[Q for Q in old if survives(Q,opt)]
    if not remaining:
        leaf[depth]+=1
        return
    if depth>=20:raise AssertionError("uncertified domain")
    T,U,V=box
    weight=(10,4-L*cs(T[1]),4-L*cs(T[1]))
    j=max(range(3),key=lambda j:(box[j][1]-box[j][0])*weight[j])
    a,b=box[j];mid=(a+b)/2
    for I in ((a,mid),(mid,b)):
        child=box.copy();child[j]=I
        visit2(child,remaining,depth+1)
visit2([(F(0),F(5,12)),(F(0),F(1)),(F(0),F(1))],
       [Q for Q in qsets if Q not in at_zero])
print("Coverings outside winning orbit:", len(qsets)-len(at_zero))
print("Area >29 excluded, and equality can only have (c,s)=(7,3)/sqrt(58).")
print("Closed boxes discharged:",sum(leaf.values()),"distribution",sorted(leaf.items()))
# Determine every attaining marked board, on the positively tilted slope 3/7.
def mirror(i): return 8*(i//8)+7-i%8
def orbit(Q): return set(rotations(Q))|set(rotations([mirror(i) for i in Q]))
def separated(x,y,H,K):
    return max(abs(x-H),abs(y-K))>=4 or abs(2*(x-H)+5*(y-K))>=18 or abs(5*(x-H)-2*(y-K))>=18
# Line aH+bK=z: boundaries of all possible separating half-planes for tiles plus the parameter bounds.
lines={(1,0,F(-1,2)),(1,0,F(1,2)),(0,1,F(-1,2)),(0,1,F(1,2))}
for a,b,w in ((1,0,4),(0,1,4),(2,5,18),(5,-2,18)):
 for x,y in xy:
  for S in [-1,1]:
   z=a*x+b*y+S*w
   if abs(z)<=F(abs(a)+abs(b),2):lines.add((a,b,z))
vertices=set()
for (a,b,z),(c,d,w) in combinations(lines,2):
    det=a*d-b*c
    if not det:continue
    H,K=(d*z-b*w)/det,(a*w-c*z)/det
    if max(abs(H),abs(K))<=F(1,2):vertices.add((H,K))
cover={}
witness={}
for H,K in sorted(vertices):
    tiles={i for i,(x,y) in enumerate(xy) if separated(x,y,H,K)}
    for Q in qsets:
        if Q not in at_zero and all(i in tiles for i in Q):
            cover.setdefault(min(orbit(Q)),set()).add(Q)
            witness.setdefault(min(orbit(Q)),(Q,H,K))
print("Finite center test:",len(lines),"lines,",len(vertices),"vertices")
print("Area-29 marked-board classes:",len(cover))
print("Fixed orientation labeled counts:",[len(v) for v in cover.values()])
print("Marked-board layouts over both signs:",sum(len(orbit(k)) for k in cover))
for k in sorted(witness):
 print(" ".join("abcdefgh"[i%8]+str(i//8+1) for i in k), "witness ",witness[k], "D4 orbit size",len(orbit(k)))

# Verify the four printed constructions by direct substitution, without interval arithmetic.
examples=[((2,15,31,40,53),F(-1,2),F(-3,10)),((9,15,39,40,60),F(-3,8),F(1,4)),((9,22,39,40,60),F(-23,58),F(15,58)),((3,14,31,32,60),F(-1,10),F(0))]
for Q,H,K in examples:
    assert Q in qsets and Q not in at_zero
    assert max(abs(H),abs(K))<=F(1,2)
    assert all(separated(*xy[i],H,K) for i in Q)
assert set(cover)=={min(orbit(Q)) for Q,H,K in examples}
print("All four displayed constructions verified directly.")
