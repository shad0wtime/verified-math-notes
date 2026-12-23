"use strict";
/*
 Exact finite-language verifier for the non-wrapping, relay-sowing game.
   node --max-old-space-size=4096 verify-all.js forward 4
   node --max-old-space-size=4096 verify-all.js reverse 4
 'forward' reads words from the farthest pit toward the store; 'reverse'
 reads them from the store outward and reconstructs the previous carry.
 No external packages, hashes, or floating-point game calculations.
*/
const assert=require("node:assert/strict"), auditLocal=require("./audit-local.js");
const dir=process.argv[2]||"forward", ks=(process.argv[3]?[+process.argv[3]]:[1,2,3,4]);
assert.equal(dir,"reverse");
const minimumLengths={
 1:[1,3,3,7,7,11,11],
 2:[2,5,6,6,8,8,8,14,20,20,20,20,20,20,20],
 3:[3,7,8,8,8,12,12,12,15,15,16,16,24],
 4:[4,9,10,11,11,11,11,14,17,19,19,25,25,25,25,25,25,25,35,35,35,35,35,35,35,35]
};

function advance(automaton,k,r) {
  const {edges,final}=automaton;
  const byPair=new Map(), pairs=[], prod=[], incoming=[], ends=[];
  function state(q,h) {
    const key=q+":"+h;
    if(byPair.has(key)) return byPair.get(key);
    const i=pairs.length;
    byPair.set(key,i); pairs.push([q,h]); prod.push([]); incoming.push([]);
    ends.push(final[q] && h===(dir==="forward"?1:0));
    return i;
  }
  state(0,dir==="forward"?0:1);
  for(let i=0;i<pairs.length;i++) {
    const [q,h]=pairs[i];
    for(const [v,oldDest] of edges[q]) {
      function link(output,next) {
        const j=state(oldDest,next); prod[i].push([output,j]); incoming[j].push(i);
      }
      if(dir==="forward") {
        if(h===0) { link(v,0); if(v>0) link(0,v); }
        else if(h===1) { if(v>0) link(0,v+1); }
        else link(v+1,h-1);
      } else {
        if(h===0) link(v,0);
        else {
          if(h===v) link(0,0);            // chose this pit
          if(v>0 && h===v+1) link(0,1);   // last seed triggered relay
          if(h<k+r) link(v+1,h+1);       // passed through with seed(s) left
        }
      }
    }
  }
  const keep=new Set(), back=[];
  for(let i=0;i<ends.length;i++) if(ends[i]) {keep.add(i);back.push(i);}
  for(let i=0;i<back.length;i++) for(const j of incoming[back[i]])
    if(!keep.has(j)) {keep.add(j);back.push(j);}
  const stats={score:r,reachable:pairs.length,productive:keep.size};
  if(!keep.has(0)) {
    stats.localAudit=auditLocal({edges,final,pairs,byPair,keep,cap:k+r});
    return {next:null,stats,minLength:null};
  }
  // Standard subset construction on a trimmed NFA. Missing edges reject.
  const sets=[[0]], ids=new Map([["0",0]]), dg=[], df=[], distance=[0];
  let minLength=null;
  for(let i=0;i<sets.length;i++) {
    const finish=sets[i].some(q=>ends[q]); df.push(finish);
    if(finish&&minLength===null) minLength=distance[i];
    const targets=new Map();
    for(const q of sets[i]) for(const [v,d] of prod[q]) if(keep.has(d)) {
      if(!targets.has(v)) targets.set(v,new Set());
      targets.get(v).add(d);
    }
    const row=[];
    for(const [v,S] of targets) {
      const T=Array.from(S).sort((a,b)=>a-b),key=T.join(",");
      if(!ids.has(key)) {ids.set(key,sets.length);sets.push(T);distance.push(distance[i]+1);}
      row.push([v,ids.get(key)]);
    }
    dg.push(row.sort((a,b)=>a[0]-b[0]));
  }
  // Refine right-language-equivalence classes until no classes change.
  let part=df.map(b=>Number(b));
  while(true) {
    const names=new Map();
    const newer=dg.map((row,i)=>{
      const key=Number(df[i])+";"+row.map(([v,j])=>v+"/"+part[j]).join(",");
      if(!names.has(key)) names.set(key,names.size);
      return names.get(key);
    });
    if(newer.every((v,i)=>v===part[i])) break;
    part=newer;
  }
  assert.equal(part[0],0);
  const size=part.reduce((a,b)=>Math.max(a,b),0)+1;
  const g=new Array(size), f=new Array(size);
  for(let i=0;i<part.length;i++) if(g[part[i]]===undefined){
    g[part[i]]=dg[i].map(([v,j])=>[v,part[j]]); f[part[i]]=df[i];
  }
  stats.localAudit=auditLocal({edges,final,pairs,byPair,keep,cap:k+r,sets,dg,part,g,f});
  stats.minDfa=size; stats.minLength=minLength;
  stats.determinized=sets.length;
  stats.membershipUpper=sets.reduce((a,z)=>a+z.length,0);
  stats.maxSubset=sets.reduce((a,z)=>Math.max(a,z.length),0);
  stats.rowsForward=edges.length;
  stats.oldEdges=edges.reduce((a,z)=>a+z.length,0);
  stats.newEdges=g.reduce((a,z)=>a+z.length,0);
  stats.rssMaxKB=process.resourceUsage().maxRSS;
  return {next:{edges:g,final:f},stats,minLength};
}
for(const k of ks) {
  assert.ok(minimumLengths[k]);
  let A={edges:[[[k,0]]],final:[true]};
  for(let r=1;r<=minimumLengths[k].length+1;r++) {
    const result=advance(A,k,r); console.log(JSON.stringify(result.stats));
    if(r<=minimumLengths[k].length) {
      assert.ok(result.next); assert.equal(result.minLength,minimumLengths[k][r-1]);
      A=result.next;
      if(k===4 && r===26){
        const disk=require("node:fs").readFileSync(require("node:path").join(__dirname,"lean-a26-rows.txt"),"utf8").trimEnd().split("\n");
        assert.equal(disk.length,A.edges.length);
        for(let ii=0;ii<disk.length;ii++){
          const expected=ii+"|"+Number(A.final[ii])+"|"+A.edges[ii].map(e=>e[0]+":"+e[1]).join(",");
          assert.equal(disk[ii],expected,"Full graph mismatch at row "+ii);
        }
        console.log("All "+disk.length+" explicit Lean automaton rows match the audited native automaton, including every accepting bit and labelled edge.");
      }
    } else assert.equal(result.next,null);
  }
}
console.log("Every requested all-length upper bound and least-length threshold checked.");
