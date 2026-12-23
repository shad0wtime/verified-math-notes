"use strict";
/* Independent check of local language-inclusion obligations.  Enumerate possible
incoming hands and apply the *forward* physical rule; don't assume the reversed
product or the DFA minimizer is valid.  No cryptographic digests are premises. */
const assert=require("node:assert/strict");
function auditLocal({edges,final,pairs,byPair,keep,cap,sets,dg,part,g,f}) {
 function scan(i,act) {
   const [q,h]=pairs[i];
   for(const [v,nq] of edges[q]){
     // All possible incoming hands: not started; a forced relay; passing with h+1.
     for(const u of (h===0?[0,1]:[0,1,h+1])) {
       if(u>cap)continue;
       function forward(z,next){if(next===h){
         const j=byPair.get(nq+":"+u);assert(j!==undefined);act(z,j);
       }}
       if(u===0){forward(v,0);if(v>0)forward(0,v)}
       else if(u===1){if(v>0)forward(0,v+1)}
       else forward(v+1,u-1);
     }
   }
 }
 function member(s,j){
   let a=0,b=s.length;
   while(a<b){let m=(a+b)>>>1;if(s[m]<j)a=m+1;else b=m}
   return s[a]===j;
 }
 let dead=0,present=0,liveEdges=0;
 for(let i=0;i<pairs.length;i++)if(!keep.has(i)){
   dead++;const [q,h]=pairs[i];assert(!(final[q]&&h===0));
   scan(i,(_,j)=>assert(!keep.has(j)));
 }
 if(!keep.has(0))return {dead,memberships:0,liveEdges:0};
 assert.equal(part[0],0); assert(member(sets[0],0));
 for(let s=0;s<sets.length;s++){
   const cls=part[s];
   for(const i of sets[s]){
     present++;assert(keep.has(i));
     const [q,h]=pairs[i]; if(final[q]&&h===0)assert(f[cls]);
     scan(i,(z,j)=>{
       if(!keep.has(j))return;
       liveEdges++;
       const t=dg[s].find(e=>e[0]===z);
       assert(t!==undefined && member(sets[t[1]],j),"uncovered subset transition");
       assert(g[cls].some(e=>e[0]===z && e[1]===part[t[1]]),"uncovered minimized transition");
     });
   }
 }
 return {dead,memberships:present,liveEdges};
}
module.exports=auditLocal;
