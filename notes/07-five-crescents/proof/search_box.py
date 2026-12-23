"""Untrusted certificate discovery in doubled coordinates; all computation integer on a dyadic grid."""
import sys,itertools,time
from collections import Counter
from functools import lru_cache
N=256 # scaling for x,y,h,k,p,q
xy=[(2*(i%8)-7,2*(i//8)-7) for i in range(64)]
att=[sum(1<<j for j,(X,Y) in enumerate(xy) if x==X or y==Y or abs(x-X)==abs(y-Y)) for x,y in xy]
full=(1<<64)-1
def covers():
 for a in range(60):
  for b in range(a+1,61):
   ab=att[a]|att[b]
   for c in range(b+1,62):
    abc=ab|att[c]
    for d in range(c+1,63):
     v=abc|att[d]
     for e in range(d+1,64):
      if v|att[e]==full: yield a,b,c,d,e
qs=[q for q in covers() if not all(abs(xy[i][0])+abs(xy[i][1])>=10 for i in q)]
assert len(qs)==4856
def opts(box):
 (p,P),(q,Q),(h,H),(k,K)=box;n=N
 if q>P or P*P+Q*Q<58*n*n or p+h>8*n or p+k>8*n: return [()]*64
 A=(max(0,p-Q),P-q);B=(p+q,P+Q); txy=p+n;tg=max(58*n*n,p*p+q*q)+2*p*n
 op=[]
 for xx,yy in xy:
  x=xx*n;y=yy*n;X=(x-H,x-h);Y=(y-K,y-k)
  def interval_product(C,Y):
   a,y=C;u,v=Y
   return (a*u if u>=0 else y*u,y*v if v>=0 else a*v)
  ax,AX=interval_product(A,X);bx,BX=interval_product(B,X)
  ay,AY=interval_product(A,Y);by,BY=interval_product(B,Y)
  G=ax+by,AX+BY;J=bx-AY,BX-ay
  z=tuple(i for i,(u,t) in enumerate(((X[1],txy),(-X[0],txy),(Y[1],txy),(-Y[0],txy),(G[1],tg),(-G[0],tg),(J[1],tg),(-J[0],tg))) if u>=t)
  op.append(z)
 return op
@lru_cache(None)
def obs(i,k,z):
 dx=(xy[i][0]-xy[k][0])//2;dy=(xy[i][1]-xy[k][1])//2
 if z%2:dx=-dx;dy=-dy
 a,b=(dx+dy-2,dy-dx) if z<6 else (dx-dy-2,dx+dy)
 return max(a,0)**2+max(b,0)**2<=58
def surv(q,op):
 if not all(op[i] for i in q):return False
 def go(j,l):
  if j==5:return True
  i=q[j]
  for z in op[i]:
   if z>=4 and any(w==z^1 and obs(i,k,z) for k,w in l): continue
   if go(j+1,l+[(i,z)]):return True
  return False
 return go(0,[])
hist=Counter();nodes=0;maxdep=0;root=None
def visit(b,old,depth):
 global nodes,maxdep
 nodes+=1
 maxdep=max(maxdep,depth)
 if nodes%10000==0: print('...',nodes,depth,b,len(old),flush=True,file=sys.stderr)
 op=opts(b)
 new=[q for q in old if surv(q,op)]
 if not new:hist[depth]+=1;return -1
 widths=[(u-l)*w for (l,u),w in zip(b,(4,3,2,2))]
 j=widths.index(max(widths));l,u=b[j];mid=(l+u)//2
 if l==mid:raise Exception((depth,b,len(new)))
 b1=b.copy();b2=b.copy();b1[j]=(l,mid);b2[j]=(mid,u)
 return [j,visit(b1,new,depth+1),visit(b2,new,depth+1)]
if __name__=='__main__':
 import json
 t=time.time()
 root=visit([(5*N,8*N),(0,8*N),(0,3*N),(0,3*N)],qs,0)
 open('boxes.json','w').write(json.dumps(root))
 print(nodes,maxdep,sorted(hist.items()),time.time()-t)
