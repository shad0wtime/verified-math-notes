#!/usr/bin/env python3
"""Independent seed-by-seed check of finite examples; the general theorem is in the PDF.
Run with Python 3. No dependencies. Options: --max-k 4 (default 6).
"""
from argparse import ArgumentParser
from collections import Counter
from bisect import bisect_left
from random import Random

def play(seed_counts, start):
    a = list(seed_counts)
    hand = a[start]
    if not hand:
        return None
    a[start] = 0
    d = start
    while hand > 0:
        d -= 1
        if d == 0:
            return tuple(a) if hand == 1 else None
        empty = a[d] == 0
        a[d] += 1
        hand -= 1
        if hand == 0:
            if empty:
                return None
            hand, a[d] = a[d], 0
    raise AssertionError("unreachable")

def label_set(a0, starts):
    B = {s+t for t,s in enumerate(starts,1)}
    physical = set(); outputs = set(B)
    for d in range(1,starts[-1]+1):
        t = bisect_left(starts,d)+1
        x = d+t-1
        assert x not in B
        physical.add(x)
        outputs.add(x-a0[d] + int(d in starts))
    assert physical | B == set(range(1, starts[-1]+len(starts)+1))
    return outputs

def monotone(k):
    P=k+1; cap=2*P*(P+1)+2
    counts=Counter(); best=()
    def visit(a, starts):
        nonlocal best
        for g in range(1,cap+1):
            s=len(a)-1+g
            b=play(a+(k,)*g, s)
            if b is None:
                continue
            sub=starts+(s,)
            counts[len(sub)]+=1
            if len(sub)>len(best): best=sub
            if len(sub)>1:
                assert set(range(1,len(sub)+1)) <= label_set((0,)+(k,)*s, sub)
            visit(b, sub)
    visit((0,), ())
    return counts,best

def count_identity_cases():
    # The eventual preimage-count identity is exact on interior indices, even
    # for arbitrary sample start patterns that do not form legal plays.
    rng=Random(20261222); tests=0
    for P in range(2,12):
        for alpha in range(P):
            for _ in range(9):
                n=110
                starts=[d for d in range(1,n+1) if d%P!=alpha and rng.random()<.45]
                B={s+t for t,s in enumerate(starts,1)}
                A=set(); M=Counter()
                for d in range(1,n+1):
                    # If d lies past the last sample start, use the next formal
                    # start index for activation: the finite-word label check
                    # concerns preimages of indices well before the right end.
                    t=bisect_left(starts,d)+1; x=d+t-1
                    if d%P==alpha: A.add(x)
                    b=0 if d%P==alpha else P
                    M[x-b+int(d in starts)]+=1
                M.update(B)
                for y in range(1,n-P):
                    assert M[y]==1+(y in A)+(y in B)-(y+P in A)-(y+P+1 in B)
                    tests+=1
    return tests

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--max-k',type=int,default=6);args=p.parse_args()
    expected=(2,3,6,7,7,7)
    print('Interior token-count identities checked:',count_identity_cases())
    for k in range(1,args.max_k+1):
        counts,w=monotone(k)
        if k<=len(expected): assert len(w)==expected[k-1]
        print('k=%d maximum=%d example=%s finite witnesses by length=%s'%(k,len(w),w,dict(sorted(counts.items()))))
