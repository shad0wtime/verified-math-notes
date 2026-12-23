"""Check the short and long witnesses by direct arithmetic; check the simultaneous
outside-in recognition test against direct digit enumeration on small bases."""
from itertools import product
def val(w,b):
    x=0
    for a in w: x=b*x+a
    return x
def direct(w,k,G):
    if not w or not w[0] or not w[-1] or any(not 0<=d<G for d in w):return None
    if val(w,G)!=k*val(w[::-1],G):return None
    c=0;internal=[]
    for a,d in zip(w,reversed(w)):
        c,r=divmod(k*a+c,G)
        assert r==d
        internal.append(c)
    assert internal.pop()==0
    return tuple(internal[::-1])
A=(37842,15076875,23654402,7)
B=(37842,15093093,1875748,1666986,13332874,6300208,12332973,4974769,7699754,5974670,9025193,10607889,8025292,9266232,25208569,23654405,7)
k,b,m,G=4781,4781,577,25846085
u=direct(A,k,G);v=direct(B,k,G)
assert u==(4375,2788,7)
assert v==(4375,4663,1714,1484,1962,1669,1105,1424,920,2281,1165,2466,308,346,2791,7)
assert direct(u,m,b)!=None and direct(v,m,b)==None
assert [m1 for m1 in range(2,b) if m1*v[0]%b==v[-1] and 0<=v[0]-m1*v[-1]<m1]==[577]
for w in A,B:
    carries=(0,)+direct(w,k,G)[::-1]+(0,); L=len(w); D=k*k-1
    for t in [0,1,10,97,10**8]:
        lifted=tuple(reversed([a+t*(k*carries[L-j]+carries[j+1]) for j,a in enumerate(reversed(w))]))
        assert direct(lifted,k,G+t*D)==direct(w,k,G)
def upper(w,k,G):
    M=len(w); a=z=0; high=[]; low=[]; D=k*k-1
    for i in range((M+1)//2):
        p,q=w[i],w[-i-1]
        lo,r=divmod(G*(k*a+q)-(k*p+z),D)
        hi,s=divmod(G*(k*q+a)-(k*z+p),D)
        if r or s or not min(lo,hi)>=int(i==0) or max(lo,hi)>=G: return None
        high.append(hi);low.append(lo);a,z=p,q
    centre=[]
    if M%2==0:
        x,r=divmod(G*a-z,k-1)
        if r or not 0<=x<G:return None
        centre=[x]
    return tuple(high+centre+low[::-1])
def lower(w,m,b):
    if not w or not w[0] or not w[-1] or max(w)>=b:return False
    u=v=0
    for i in range(len(w)//2):
        p,q=w[i],w[-i-1]
        u,r=divmod(m*p+u-q,b)
        v=p+b*v-m*q
        if r or min(u,v)<0 or max(u,v)>=m:return False
    if len(w)%2:return m*w[len(w)//2]+u==w[len(w)//2]+b*v
    return u==v
cands=checks=accepted=0
for G in range(3,9):
    for k in range(2,G):
        for L in range(2,6):
            actual={}
            for d in product(range(G),repeat=L):
                c=direct(d,k,G)
                if c is not None:actual[c]=d
            found={}
            for w in product(range(k),repeat=L-1):
                cands+=1
                reconstructed=upper(w,k,G)
                if reconstructed is not None: found[w]=reconstructed
                for b in range(3,9):
                    for m in range(2,b):
                        assert lower(w,m,b)==(direct(w,m,b) is not None)
                        checks+=1
            assert actual==found
            accepted+=len(found)
print('PASS: both complete upper products, lower success/failure, unique possible lower multiplier.')
print('PASS: identical carry words at five lifted bases (including t=100000000).')
print('PASS: upper carry candidates, direct upper palintiples, lower state checks:',cands,accepted,checks)

