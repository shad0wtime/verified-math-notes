"""Independent literal parking-rule checks for the product and joint thinning.
Run: python3 check_parking.py. Standard library only. n <= 5."""
from collections import Counter
from itertools import combinations, product
from math import comb,prod
def target(n,h):
    c=Counter()
    for start in combinations(range(n+h),h):
        def park(i,free,word,luck):
            if i==n:
                signs=''.join('A' if a<b else 'T' if a==b else 'D' for a,b in zip(word,word[1:]))
                c[signs,luck]+=1
                return
            for a in range(n+h):
                space=a if a in free else max((v for v in free if v>a),default=-1)
                if space!=-1:
                    park(i+1,free-{space},word+[a],luck|(int(a==space)<<i))
        park(0,set(range(n+h))-set(start),[],0)
    return c
def predicts(n,h,pattern,S):
    blocks=[]; start=0
    for i in list(range(n-1))+([n-1] if n else []):
        if i==n-1 or pattern[i]=='*':
            leads={start}|{p+1 for p in range(start,i) if pattern[p]=='A'}
            L=i+1-start
            req={p for p in range(start,i+1) if S>>p&1}
            if not req<=leads: return 0
            blocks.append((L,len(leads),len(req)));start=i+1
    m=K=T=0; val=1
    for l,k,s in reversed(blocks):
        val*=comb(m+K-T+k,k)
        m+=l;K+=k;T+=s
    return val*comb(n+K-T+h,h)
def all_thin(n,h,base):
    counts=Counter()
    for (w,l),v in base.items():
        for marked in combinations(range(2*n+h),h):
            K=set(marked)
            w2=''.join('D' if i in K and s=='T' else s for i,s in enumerate(w))
            l2=sum(bool(l>>i&1 and n-1+i not in K)<<i for i in range(n))
            counts[w2,l2]+=v
    return counts
pats=pairs=0
for n in range(1,6):
    clean=target(n,0)
    for h in range(3):
        direct=clean if not h else target(n,h)
        assert all_thin(n,h,clean)==direct
        for p in map(''.join,product('AT*',repeat=n-1)):
            pool=[(l,v) for (a,l),v in direct.items() if all(x=='*' or x==y for x,y in zip(p,a))]
            for S in range(1<<n):
                observed=sum(v for l,v in pool if l&S==S)
                assert observed==predicts(n,h,p,S),(n,h,p,S)
                pats+=1
        pairs+=sum(direct.values())
print('PASS mixed requirement counts:',pats)
print('PASS exact joint thinning laws: 15 sizes; successful labelled word/layout pairs:',pairs)

