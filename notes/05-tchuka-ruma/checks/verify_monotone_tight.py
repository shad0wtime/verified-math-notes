"""Independent enumeration of U(k,0) using the PQ compressed-gap bound.
Distances increase outward. No third-party libraries. Use Python 3, without -O.
A state is the residual suffix up to and including its outermost previous start.
"""
def advance(old,k,g):
    pile=[0,*old,*([k]*g)]
    d=len(pile)-1
    h,pile[d]=pile[d],0
    while h:
        e=d-h
        if e<0:
            return None
        # Strictly between successive endpoints there is exactly one deposit.
        for j in range(e+1,d):
            pile[j]+=1
        if e==0:
            return tuple(pile[1:])
        if pile[e]==0:
            return None
        h,pile[e]=pile[e]+1,0
        d=e
    raise AssertionError("positive starting load")
def exact(k):
    front={()}; depth=0
    gap=(k+1)*(k+2)
    while front:
        next_layer=set()
        for s in front:
            for g in range(1,gap+1):
                target=advance(s,k,g)
                if target is not None:
                    next_layer.add(target)
        if not next_layer:
            return depth
        depth+=1
        front=next_layer
if __name__=="__main__":
    results=[exact(k) for k in range(1,7)]
    assert results==[2,3,6,7,7,7]
    print("Increasing starts: exact U(k,0) at k=1..6 with gap <= (k+1)(k+2):",results)
