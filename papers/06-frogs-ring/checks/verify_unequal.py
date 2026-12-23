"""Independent bounded winding searches and literal trajectory checks for supplement.
Python 3 standard library only. Use python verify_unequal.py. Counts include
unit seam crossings on wraparound moves of the relevant colour. The blank is
at position p initially and q in the goal; fixing it would be a different puzzle.
"""
from collections import deque

def size(p,q): return p+q+1

def start(p,q):
    return list(range(1,p+1))+[0]+list(range(-1,-q-1,-1))

def goal(p,q,A,B):
    s=[0]*(p+q+1)
    for i in range(p): s[q+1+(i+A)%p]=i+1
    for j in range(q): s[(j-B)%q]=-(j+1)
    return s

def edges(mask,z,L):
    for d in (1,-1):
        for m in (1,2):
            i=(z-d*m)%L
            if bool(mask>>i&1) != (d==1): continue
            if m==2 and bool(mask>>((i+d)%L)&1)==(d==1): continue
            yield (mask^((1<<i)|(1<<z)) if d==1 else mask,
                   i, int(d==1 and z<i), int(d==-1 and z>i))

def reachable_windings(p,q,K):
    L=size(p,q); ini=((1<<p)-1,p,0,0); target=((1<<p)-1)<<(q+1)
    queue=deque([ini]); seen={ini}; result=set()
    while queue:
        mask,z,A,B=queue.popleft()
        if mask==target and z==q: result.add((A,B))
        for M,new_z,dA,dB in edges(mask,z,L):
            x=(M,new_z,A+dA,B+dB)
            if x not in seen and max(x[2:])<=K:
                seen.add(x);queue.append(x)
    return result

def balanced_half(n,side):
    L=2*n+1;z=n; moves=[]
    for t in range(n):
        d=1 if t%2==0 else -1
        for m in [2]*t+[1]:
            i=z-d*m;moves.append((i,z));z=i
    if (z==0)!=(side=="left"):
        moves=[(L-1-i,L-1-j) for i,j in moves]
    return moves

def certificate(p,q,A,B,kind):
    s=start(p,q); L=len(s); stats=[0,0,0]
    def move(i,expected_z=None):
        i%=L;z=s.index(0)
        if expected_z is not None: assert z==expected_z
        d=(s[i]>0)-(s[i]<0);m=(d*(z-i))%L
        assert d!=0 and (m==1 or (m==2 and s[(i+d)%L]*d<0))
        stats[0]+=1;stats[1]+=(d==1 and z<i);stats[2]+=(d==-1 and z>i)
        s[z],s[i]=s[i],0
    def near(d,m):
        move(s.index(0)-d*m)
    def circuit(d):
        for _ in range((p if d>0 else q)+1):
            z=s.index(0)
            near(d,1 if s[(z-d)%L]*d>0 else 2)
    if kind=="near":
        assert p==q+1
        for i,j in balanced_half(q,'left'): move(i+1,j+1)
        for _ in range(A): circuit(1)
        for _ in range(B): circuit(-1)
        for _ in range(q): near(-1,2)
        near(1,1)
        for _ in range(q): near(1,2)
        for i,j in reversed(balanced_half(q,'right')): move(2*q-j,2*q-i)
    else:
        assert q==1 and p>=3 and A>=2*B
        for _ in range(B*L): near(-1,1);near(1,2)
        for _ in range(A-2*B): circuit(1)
        for _ in range(p): near(-1,1);near(1,2)
        near(-1,1)
    assert s==goal(p,q,A,B)
    assert stats==[p*q+p+q+(p+1)*A+(q+1)*B,A,B]

if __name__=="__main__":
    K=10
    for p,q,kind in ([(q+1,q,'near') for q in range(1,6)]
                     +[(p,1,'single') for p in range(3,13)]):
        observed=reachable_windings(p,q,K)
        wanted={(A,B) for A in range(K+1) for B in range(K+1)
                if kind=='near' or A>=2*B}
        assert observed==wanted
        for A,B in wanted: certificate(p,q,A,B,kind)
        print(f"{p}W+{q}B: all winding pairs 0..{K} match; replayed {len(wanted)} witnesses.")
