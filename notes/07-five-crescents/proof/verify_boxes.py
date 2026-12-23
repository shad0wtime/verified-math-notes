"""Independent replay of the 904-leaf alternative integer certificate.
For each distinct leaf option set, re-test ALL nonwinner coverings; this does
not depend on the discoverer's candidate-inheritance bookkeeping. Pure integers.
"""
import json
from pathlib import Path
from collections import Counter
from search_box import N,qs,opts,surv
tree=json.loads(Path(__file__).with_name('boxes.json').read_text())
verified=set()
depths=Counter()
def visit(t,box,d=0):
 if t==-1:
  os=tuple(opts(box))
  if os not in verified:
   assert all(not surv(Q,os) for Q in qs),'a covering admits a choice with no decisive pair'
   verified.add(os)
  depths[d]+=1
  return
 assert isinstance(t,list) and len(t)==3 and t[0] in (0,1,2,3)
 j,l,r=t;a,b=box[j];m=(a+b)//2
 assert a<m<b
 left=box.copy();right=box.copy();left[j]=(a,m);right[j]=(m,b)
 visit(l,left,d+1);visit(r,right,d+1)
visit(tree,[(5*N,8*N),(0,8*N),(0,3*N),(0,3*N)])
assert len(qs)==4856 and sum(depths.values())==904 and len(verified)==382
print('Nonwinning 5-queen sets:',len(qs))
print('Independently replayed closed leaves:',sum(depths.values()),'maximum depth:',max(depths))
print('Distinct possible-option lists:',len(verified))
print('Each was checked against every eligible five-mark set, not just inherited candidates.')
