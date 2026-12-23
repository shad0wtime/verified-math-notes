"""Independent exact-integer audit of Bell drawing versus formal pattern definition.
This test is supplemental. It is not used to discharge any Lean hypothesis."""
from sys import argv
def verify(n):
    def v(r,j):return 1+4*r+j%4
    xy=[(0,0)]
    a,b=1,0
    for r in range(n):
        x,y=a,b
        for j in range(4):
            xy.append((x,y));x,y=-y,x
        a,b=a-b,a+b
    # Physical drawing: collect ALL points on each drawn diameter and on
    # each closed square edge, sort by projection, take adjacent triples.
    drawn=set()
    def add_line(ids):
        for x,m,y in zip(ids,ids[1:],ids[2:]):
            drawn.add((x,m,y));drawn.add((y,m,x))
    for a,b in [(1,0),(0,1),(1,1),(1,-1)]:
        ids=[i for i,(x,y) in enumerate(xy) if x*b==y*a]
        add_line(sorted(ids,key=lambda i:xy[i][0]*a+xy[i][1]*b))
    for r in range(n):
        for j in range(4):
            (x,y),(X,Y)=xy[v(r,j)],xy[v(r,j+1)]
            dx,dy=X-x,Y-y
            def pos(a,b):return (a-x)*dx+(b-y)*dy
            ids=[i for i,(a,b) in enumerate(xy) if (a-x)*dy==(b-y)*dx and 0<=pos(a,b)<=dx*dx+dy*dy]
            add_line(sorted(ids,key=lambda i:pos(*xy[i])))
    # Exact translation of Great.Model.Pattern.pts, including reversals,
    # with all three IDs on the finite board.
    model=set()
    for r in range(n):
        for j in range(4):
            args=[(v(r+1,j),v(r,j+1),v(r+1,j+1)),(v(r,j),v(r+2,j+3),v(r+4,j+2))]
            if r<2:args += [(v(r,j),0,v(r,j+2)),(0,v(r,j),v(r+2,j+3))]
            for m in args:
                if max(m)<len(xy):model.update([m,m[::-1]])
    if model!=drawn:raise ValueError((n,model-drawn,drawn-model))
    return len(model)
if __name__=='__main__':
    n=int(argv[1]) if len(argv)>1 else 40
    counts=[verify(i) for i in range(1,n+1)]
    print(f'PASS: every directed triple agrees for G1 through G{n}.')
    print(f'G{n}: {4*n+1} holes, {counts[-1]} directed jumps.')

