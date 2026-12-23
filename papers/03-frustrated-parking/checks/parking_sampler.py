"""Constructive sampler for frustrated parking with initial occupancy, adjacent
rise/tie constraints, and required lucky cars. Python 3; no dependencies.

Public functions: make_blocks(n,spec,S), sample(bs,h,rng), encode(bs,initial,a),
decode(bs,skeletons,composition). Car and spot indices in this script start at 0.
The initial layout is a tuple of booleans: True for an occupied spot.
"""
from dataclasses import dataclass
from itertools import combinations, product
from math import comb, prod
from random import Random

@dataclass(frozen=True)
class Block:
    groups: tuple
    forced: frozenset
    @property
    def ell(self): return len(self.groups)
    @property
    def k(self): return 1 + self.groups[-1]
    @property
    def s(self): return len(self.forced)
    def leader(self,t): return t == 0 or self.groups[t] != self.groups[t-1]

def make_blocks(n,spec,S):
    """spec has n-1 symbols: A (strict ascent), P (tie), * (unrestricted)."""
    if n < 0 or len(spec)!=max(0,n-1) or not set(spec)<=set("AP*"):
        raise ValueError("invalid comparison specification")
    if not set(S)<=set(range(n)):
        raise ValueError("required lucky car index out of range")
    if not n: return ()
    out=[]; i=0
    for j in range(n):
        if j+1<n and spec[j]!="*": continue
        group=[0]
        for pos in range(i,j): group.append(group[-1]+(spec[pos]=="A"))
        block=Block(tuple(group),frozenset(x-i for x in S if i<=x<=j))
        if any(not block.leader(t) for t in block.forced):
            raise ValueError("a driver repeating the preceding preference cannot be lucky")
        out.append(block);i=j+1
    return tuple(out)

def width(bs):
    return sum(b.ell+b.k-b.s for b in bs)

def encode(bs,initial,a):
    """Invert a valid constrained pair; rejects invalid intermediate states."""
    assert len(a)==sum(b.ell for b in bs)==sum(not x for x in initial)
    if not bs:
        assert all(initial)
        return (), (len(initial),)
    b=bs[0];w=a[:b.ell]
    P=tuple(w[t] for t in range(b.ell) if b.leader(t))
    assert tuple(sorted(set(P)))==P and w==tuple(P[g] for g in b.groups)
    assert min(P)>=0 and max(P)<len(initial)
    J=sum(not initial[p] for p in P)
    d=b.ell-J
    vacancies=[p for p,blocked in enumerate(initial) if not blocked]
    used=vacancies[-d:] if d else []
    cut=used[0] if d else len(initial)
    assert max(P)<cut
    prefix=list(initial[:cut])
    for p in P: prefix[p]=True
    assert all(not initial[w[t]] for t in b.forced)
    # The farthest vacancy goes to the first colliding car.
    tails=[q-p-1 for p,q in zip(used,used[1:]+[len(initial)])]
    g=[]
    for t,p in enumerate(w):
        leader=b.leader(t)
        if leader and not initial[p]: g.append(0)
        else: g.append(tails.pop()+int(leader))
    assert not tails
    sk,tc=encode(bs[1:],tuple(prefix),a[b.ell:])
    ranks={v:r for r,v in enumerate(i for i,v in enumerate(prefix) if v)}
    selected={ranks[p] for p in P}
    assert sum(tc)==len(ranks)
    # The k chosen wall ranks mark k stars of the tail composition.
    skeleton=[];gaps=[0];rank=0
    for i,stars in enumerate(tc):
        for _ in range(stars):
            if rank in selected:
                skeleton.append(len(gaps)-1);gaps.append(0)
            else: gaps[-1]+=1
            rank+=1
        if i+1<len(tc):gaps.append(0)
    for t,v in enumerate(g):
        if t not in b.forced:gaps.append(v)
    assert sum(gaps)==sum(initial)
    return (tuple(skeleton),)+sk,tuple(gaps)

def decode(bs,sk,comp):
    """Decode any legal product-coordinate tuple into a valid pair."""
    assert len(sk)==len(bs) and len(comp)==width(bs)+1 and min(comp)>=0
    if not bs:return (True,)*comp[0],()
    b=bs[0];D=width(bs[1:]); skeleton=sk[0]
    assert len(skeleton)==b.k and tuple(sorted(set(skeleton)))==skeleton
    assert 0<=min(skeleton)<=max(skeleton)<D+b.k
    gaps=comp[:D+b.k+1]; free_g=iter(comp[D+b.k+1:])
    g=[0 if t in b.forced else next(free_g) for t in range(b.ell)]
    tc=[0];selected=[];rank=0
    for i,value in enumerate(gaps):
        tc[-1]+=value;rank+=value
        if i+1==len(gaps):break
        if i in skeleton:
            selected.append(rank);tc[-1]+=1;rank+=1
        else:tc.append(0)
    prefix,tail=decode(bs[1:],sk[1:],tuple(tc))
    walls=[i for i,blocked in enumerate(prefix) if blocked]
    P=[walls[r] for r in selected]
    first=tuple(P[x] for x in b.groups)
    whole=list(prefix);units=[]
    for t,p in enumerate(first):
        leader=b.leader(t)
        if leader and not g[t]:
            whole[p]=False
        else:units.append(g[t]-int(leader))
    for t in reversed(units):whole.extend([False]+[True]*t)
    return tuple(whole),first+tail

def compositions(h,b):
    for cuts in combinations(range(h+b-1),b-1):
        edges=(-1,)+cuts+(h+b-1,)
        yield tuple(j-i-1 for i,j in zip(edges,edges[1:]))

def shape(bs):
    return tuple((width(bs[i+1:])+b.k,b.k) for i,b in enumerate(bs))

def sample(bs,h,rng):
    """Uniform over successful pairs, NOT uniform over layouts beforehand."""
    D=width(bs)
    cuts=(-1,)+tuple(sorted(rng.sample(range(h+D),D)))+(h+D,)
    c=tuple(j-i-1 for i,j in zip(cuts,cuts[1:]))
    sk=tuple(tuple(sorted(rng.sample(range(L),k))) for L,k in shape(bs))
    return decode(bs,sk,c), (sk,c)

def valid(initial,a,bs):
    """Original parking rule, independent of the construction."""
    open_spots={i for i,b in enumerate(initial) if not b}
    if len(open_spots)!=len(a): return False
    lucky=set();index=0
    for b in bs:
        P=[]
        for t in range(b.ell):
            i=index+t;p=a[i]
            if p<0 or p>=len(initial):return False
            if b.leader(t):
                if P and p<=P[-1]:return False
                P.append(p)
            elif p!=P[-1]:return False
            if p in open_spots:
                lucky.add(i);y=p
            else:
                y=max(open_spots)
                if y<=p:return False
            open_spots.remove(y)
        if any(index+t not in lucky for t in b.forced):return False
        index+=b.ell
    return not open_spots

def raw_pairs(n,h,bs):
    for walls in combinations(range(n+h),h):
        init=tuple(i in walls for i in range(n+h))
        for a in product(range(n+h),repeat=n):
            if valid(init,a,bs):yield init,a

def verify():
    tests=[(0,"",(),3),(1,"",(),4),(2,"*",(),1),(3,"A*",(0,2),1),
           (4,"*P*",(0,3),2),(4,"AP*",(1,3),2),(5,"**PA",(0,1,4),2),
           (5,"*A*P",(2,),1),(4,"P**",(),0),(4,"AAA",(0,1,2,3),2)]
    count=0
    for n,typ,S,h in tests:
        bs=make_blocks(n,typ,S)
        seen=set()
        for sk in product(*(combinations(range(L),k) for L,k in shape(bs))):
            for c in compositions(h,width(bs)+1):
                pair=decode(bs,sk,c)
                assert valid(*pair,bs)
                assert encode(bs,*pair)==(sk,c)
                assert pair not in seen
                seen.add(pair)
        assert seen==set(raw_pairs(n,h,bs))
        count+=len(seen)
        print("n=%d h=%d spec=%r required=%r code/raw pairs=%d"%(n,h,typ,S,len(seen)))
    rng=Random(81233741); trials=1200
    for _ in range(trials):
        n=rng.randrange(1,41);h=rng.randrange(41)
        typ="".join(rng.choice("*AP") for _ in range(n-1))
        S={i for i in range(n) if (not i or typ[i-1]!="P") and rng.random()<.35}
        bs=make_blocks(n,typ,S)
        pair,code=sample(bs,h,rng)
        assert valid(*pair,bs)
        assert encode(bs,*pair)==code
    print("PASS: %d product-coordinate outputs across %d complete small cases, and %d random exact round trips (n<=40, h<=40)."%(count,len(tests),trials))
if __name__=="__main__":verify()
