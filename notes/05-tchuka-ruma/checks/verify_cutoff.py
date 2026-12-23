"""Ordinary-board verifier for two no-wrap relay sowing upper bounds.
No packages needed. python3 verify_cutoff.py
Use exactly B_k(r), as smaller boards pad into that length.
These checks do not establish boundedness for every k.
"""
from itertools import product

def successors(board):
    """Enumerate every successful next board, with a right-to-left jump table."""
    n=len(board)
    # good[i]: a last seed landing in nonempty pit i will subsequently score.
    # good[n] is the terminal store. The next untouched pit has its original contents.
    good=[False]*(n+1)
    good[n]=True
    starts=[]
    for i in range(n-1, -1, -1):
        p=board[i]
        j=i+p
        if p>0:
            if j<=n and good[j]: starts.append(i)
            if j+1<=n and good[j+1]: good[i]=True
    for i in starts:
        a=bytearray(board);h=a[i];a[i]=0
        while True:
            j=i+h
            for z in range(i+1,min(j+1,n)): a[z]+=1
            if j==n:break
            h=a[j];a[j]=0;i=j
        yield bytes(a)

def literal(board,i):
    """Independent forward pit-at-a-time rule specification."""
    a=list(board);held=a[i]
    if held==0:return
    a[i]=0
    while True:
        i+=1;held-=1
        if i==len(a):return bytes(a) if held==0 else None
        a[i]+=1
        if held==0:
            if a[i]==1:return
            held,a[i]=a[i],0

def count(k,n,r):
    boards={bytes([k])*n};trace=[1]
    for _ in range(r):
        boards={w for b in boards for w in successors(b)}
        trace.append(len(boards))
    return trace

def cutoff(k,r):return (k+1)+(r-1)*(k+1)*(k+2)

if __name__=="__main__":
    for n in range(1,8):
        for b in product(range(4),repeat=n):
            assert {a for i in range(n) if (a:=literal(b,i)) is not None}==set(successors(b))
    cases={
        (1,8):[1,22,40,57,36,36,17,17,0],
        (2,16):[1,61,236,521,1584,1738,2817,4301,4413,3962,4821,4605,4699,3408,1535,1535,0],
    }
    for (k,r),expected in cases.items():
        n=cutoff(k,r);obtained=count(k,n,r)
        assert obtained==expected
        print("k =",k,"pits =",n,"distinct-board counts =",obtained)
    for k,n,score in [(1,11,7),(2,20,15)]:
        assert count(k,n,score)[-1]>0
        assert count(k,n-1,score)[-1]==0
    thresholds={
        1:[(1,1),(3,3),(7,5),(11,7)],
        2:[(2,1),(5,2),(6,4),(8,7),(14,8),(20,15)],
        3:[(3,1),(7,2),(8,5),(12,8),(15,10),(16,12),(24,13)],
        4:[(4,1),(9,2),(10,3),(11,7),(14,8),(17,9),(19,11),(25,18),(35,26)]
    }
    for k,pairs in thresholds.items():
        last=0
        for n,score in pairs:
            for r in range(last+1,score+1):assert n<=cutoff(k,r)
            last=score
        print("k =",k,"first impossible cutoff =",cutoff(k,last+1))
    print("All checks passed.")
