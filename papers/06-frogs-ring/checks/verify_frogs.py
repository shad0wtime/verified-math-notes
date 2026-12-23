"""Independent finite checks for 'How long can Dudeney's Frogs' Ring take?'
Python 3, no external packages. Default command: python verify_frogs.py
Sign + = clockwise-moving white; - = anticlockwise-moving black.
Labels increase clockwise within each initial block. No wrap-related
invariants or formula are used to generate the reachable states.
"""
from collections import deque

def start(n):
    return tuple(range(1,n+1))+(0,)+tuple(-i for i in range(1,n+1))

def goal(n,k,l):
    s=[0]*(2*n+1)
    for i in range(n):
        s[n+1+(i+k)%n]=i+1
        s[(i-l)%n]=-(i+1)
    return tuple(s)

def successors(s):
    L=len(s); z=s.index(0)
    for d in (1,-1):
        for m in (1,2):
            i=(z-d*m)%L
            if s[i]*d<=0 or (m==2 and s[(i+d)%L]*d>=0):
                continue
            a=list(s); a[z],a[i]=a[i],0
            yield tuple(a)

def minimum(n,k,l):
    return n*n+2*n+(n+1)*(k+l)

def bfs(n):
    s=start(n); Q=deque([s]); dist={s:0}
    while Q:
        x=Q.popleft(); t=dist[x]
        for y in successors(x):
            if y not in dist:
                dist[y]=t+1; Q.append(y)
    for k in range(n):
        for l in range(n):
            assert dist[goal(n,k,l)]==minimum(n,k,l)
    return len(dist)

def check_layers(n,periods):
    G={goal(n,k,l):minimum(n,k,l) for k in range(n) for l in range(n)}
    P=n*(n+1)
    T=max(G.values())+periods*P
    S={start(n)}
    for t in range(T+1):
        got=G.keys() & S
        wanted={a for a,m in G.items() if t>=m and (t-m)%P==0}
        assert got==wanted, (n,t,got^wanted)
        S={y for a in S for y in successors(a)}
    return T

def build(n,k,l,a=0,b=0):
    """Construct, and check literally, the complete trajectory for these lifts."""
    assert 0<=k<n and 0<=l<n and a>=0 and b>=0
    s=list(start(n)); L=len(s); path=[tuple(s)]
    def move(i):
        i%=L; z=s.index(0); d=(s[i]>0)-(s[i]<0)
        m=(d*(z-i))%L
        assert d and (m==1 or (m==2 and s[(i+d)%L]*d<0))
        s[z],s[i]=s[i],0
        path.append(tuple(s))
    def near(d,m):
        move(s.index(0)-d*m)
    half=[]
    for t in range(n):
        d=1 if t%2==0 else -1
        for m in [2]*t+[1]:
            z=s.index(0); near(d,m); half.append((z-d*m,z))
    for d,h in ((1,k+n*a),(-1,l+n*b)):
        for _ in range(h):
            for _ in range(n+1):
                z=s.index(0)
                near(d,1 if s[(z-d)%L]*d>0 else 2)
    for _ in range(n):
        near(1 if n%2==0 else -1,2)
    for old_from,old_to in reversed(half):
        assert s.index(0)==L-1-old_from
        move(L-1-old_to)
    assert tuple(s)==goal(n,k,l)
    assert len(path)-1==minimum(n,k,l)+(a+b)*n*(n+1)
    return path

if __name__=="__main__":
    for n in range(1,8):
        print(f"n={n}: {bfs(n):,} reachable labelled states; all {n*n} minimum lengths match.")
    for n in range(1,6):
        print(f"n={n}: every exact-length endpoint set matched through {check_layers(n,3)} moves.")
    count=0
    for n in range(1,10):
        for k in range(n):
            for l in range(n):
                for a,b in ((0,0),(1,0),(0,1),(1,2)):
                    build(n,k,l,a,b); count+=1
    print(f"{count:,} explicit construction witnesses replayed successfully.")
