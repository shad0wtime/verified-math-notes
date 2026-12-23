"""Replay only the finite mathematical certificates; no solver or external libraries.
Usage: python review_great.py /path/to/Great-boards-ten-ring-proof.zip
Alternatively pass witnesses.json or Great-boards.tex (embedded data)."""
import hashlib, json, sys, zipfile
from pathlib import Path
data_path = Path(sys.argv[1])
if data_path.suffix == '.zip':
    with zipfile.ZipFile(data_path) as z:
        raw = z.read('witnesses.json')
elif data_path.suffix == '.tex':
    s = data_path.read_text('ascii')
    marker1 = '% BEGIN GREAT WITNESSES: plain JSON\n'
    marker2 = '% END GREAT WITNESSES'
    chunk = s.split(marker1,1)[1].split(marker2,1)[0]
    raw = ''.join(x[2:] for x in chunk.splitlines()).encode('ascii')
else:
    raw = data_path.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='91f1cf73a636104f9e9e21a8ca71e2445104e250df250c2e10d83ad6acde0941'
D=json.loads(raw)
def h(r,j): return 4*r-3 + j%4 if r else 0
def aug(i,j): return 0 if i==0 else h((i+3)//4,(i-1+j)%4)
def legal(n):
    triples=set()
    def add(a,m,c):
        triples.update(((a,m,c),(c,m,a)))
    for r0 in [1,2]:
        for j in [0,1]:
            radii=list(range(r0,n+1,2))
            ray=[h(r,j+2) for r in reversed(radii)]+[0]+[h(r,j) for r in radii]
            for q in zip(ray,ray[1:],ray[2:]): add(*q)
    for r in range(2,n+1):
        for j in range(4):
            add(h(r,j),h(r-1,j+(r%2==0)),h(r,j+1))
    return triples
def run(active, target, route, triples):
    for a,m,c in route:
        assert (a,m,c) in triples and a in active and m in active and c not in active
        active.difference_update([a,m])
        active.add(c)
    assert active == {target}
def mapped(path,f): return [(f(a),f(m),f(c)) for a,m,c in path]
assert set(D)=={'bases','annulus10','neutral10'}
assert set(D['bases'])=={str(n) for n in range(5,15)}
r1=j1=r2=j2=r3=j3=0
for n in range(5,15):
    triples=legal(n); full=set(range(4*n+1)); tab=D['bases'][str(n)]
    assert set(tab)=={f'{h(r,0)},{t}' for r in range(n+1) for t in full}
    for s in full:
        j=(s-1)%4 if s else 0
        for t in full:
            path=tab[f'{aug(s,-j)},{aug(t,-j)}']
            assert len(path)==4*n-1
            run(full-{s},t,mapped(path,lambda i:aug(i,j)),triples)
            r1+=1; j1+=len(path)
A=D['annulus10']; Q=D['neutral10']
assert set(A)=={f'{4*r},{t}' for r in range(10) for t in range(40)}
for R in (7,8):
    for j in range(4):
        def place(i):
            u,v=divmod(i,4)
            return h(R+u,v+j+int(R%2==0 and u%2==1))
        for key,path in A.items():
            s,t=map(int,key.split(','))
            assert len(path)==38 and all(0<=i<40 for step in path for i in step)
            run({place(i) for i in range(40) if i!=s},place(t),mapped(path,place),legal(R+9))
            r2+=1; j2+=len(path)
        assert len(Q)==40 and all(0<=i<44 for step in Q for i in step)
        run({place(0)}|{place(i) for i in range(4,44)},place(0),mapped(Q,place),legal(R+10))
        r3+=1; j3+=len(Q)
print('labelled base replays/jumps:',r1,j1)
print('annular replays/jumps (both phases):',r2,j2)
print('connector replays/jumps:',r3,j3)
print('PASS: all finite facts, exact initial/final states and support bounds')

