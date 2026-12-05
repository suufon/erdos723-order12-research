
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {groupTable,transversals}=require('./group12-transversals.cjs');
const {compute,verifyGroupCertificate}=require('./group-difference-mip.cjs');
const {checkAffineClasses}=require('./triangle-sat.cjs');
const range=n=>Array.from({length:n},(_,i)=>i);

function affineClasses(q, lines) {
  const classes=[];
  const remaining=new Set(lines);
  for (const ray of remaining) {
    const used=new Set(ray);
    const fresh=[ray];
    for(const other of remaining) if(other!==ray && other.every(p=>!used.has(p))) {
      fresh.push(other);
      for(const p of other) used.add(p);
    }
    assert.equal(fresh.length,q);
    for(const line of fresh) assert(remaining.delete(line));
    classes.push(fresh);
  }
  assert.equal(classes.length,q+1);
  assert(checkAffineClasses(q,classes).every(line=>line.size===q*q-1));
  return classes;
}
function additive(q) {
  const rank=range(q);
  const table=rank.map(r=>rank.map(c=>(r+c)%q));
  const lines=[];
  function find(part,used,symbols) {
    const r=part.length;
    if(r===q){lines.push(part);return;}
    for(const c of rank.slice(1)){
      const s=table[r][c];
      if(!(used&(1<<c))&&!(symbols&(1<<s)))find([...part,c],used|(1<<c),symbols|(1<<s));
    }
  }
  find([0],1,1);
  return {table,lines};
}

function solve(group, restriction, budget, maxNodes) {
  const {table,lines} = group==='q7' ? additive(7) : {
    table:groupTable(group),lines:transversals(groupTable(group)).result};
  const q=table.length;
  const data=compute(table,lines);
  const points=range(q*q);
  const rank=range(q);
  const symbols=table.flat();
  const old=[
    ...rank.map(r=>rank.map(c=>r*q+c)),
    ...rank.map(c=>rank.map(r=>r*q+c)),
    ...rank.map(s=>points.filter(p=>symbols[p]===s)),
  ];
  const start=Date.now();
  let weights=null;
  if(restriction!=='any'){
    const cert=JSON.parse(fs.readFileSync('group-difference-'+group+'-'+restriction+'.json','utf8'));
    verifyGroupCertificate(data,cert.weights,cert.scale);
    weights=cert.weights.map(x=>x*cert.scale);
  }
  const index=new Int32Array(q**4);
  let columns=0;
  for(const p of points) for(let s=p+1;s<q*q;s++) {
    if(p%q===s%q||Math.floor(p/q)===Math.floor(s/q)||symbols[p]===symbols[s])continue;
    index[p*q*q+s]=++columns;
  }
  assert.equal(columns,q*q*(q-1)*(q-2)/2);
  const linePairs=q*(q-1)/2;
  const candidates=lines.flatMap((line,id)=>{
    const type=data.typeIds[id];
    return !weights || weights[type]>0 ? rank.map(b=>({id,b,type})) : [];
  });
  const firstData=columns+1;
  const length=firstData+candidates.length*linePairs;
  const L=new Int32Array(length);
  const R=new Int32Array(length);
  const U=new Int32Array(length);
  const D=new Int32Array(length);
  const C=new Int32Array(length);
  const idOf=new Int32Array(length);
  const degree=new Int32Array(firstData);
  for(let i=0;i<firstData;i++){
    U[i]=D[i]=i;
    L[i]=i?i-1:columns;
    R[i]=i===columns?0:i+1;
  }
  const decode=({id,b})=>lines[id].map((c,r)=>r*q+table[c][b]);
  let available=firstData;
  for(const [id,data] of candidates.entries()){
    const start=available;
    const line=decode(data);
    for(const [i,p] of line.entries()) for(const s of line.slice(i+1)){
      const c=index[p*q*q+s];
      assert(c>0);
      const node=available++;
      C[node]=c;
      idOf[node]=id;
      U[node]=U[c];
      D[U[c]]=node;
      D[node]=c;
      U[c]=node;
      degree[c]++;
      L[node]=node===start?start+linePairs-1:node-1;
      R[node]=node===start+linePairs-1?start:node+1;
    }
  }
  assert.equal(available,length);
  function cover(c){
    R[L[c]]=R[c]; L[R[c]]=L[c];
    for(let i=D[c];i!==c;i=D[i]) for(let j=R[i];j!==i;j=R[j]){
      D[U[j]]=D[j]; U[D[j]]=U[j]; degree[C[j]]--;
    }
  }
  function uncover(c){
    for(let i=U[c];i!==c;i=U[i]) for(let j=L[i];j!==i;j=L[j]){
      degree[C[j]]++; D[U[j]]=U[D[j]]=j;
    }
    R[L[c]]=L[R[c]]=c;
  }
  let state=null,solution,rootTries=0,nodes=0,peak=0,overQuota=0;
  const selected=[];
  const trace=[];
  const rootIds=[];
  function visit(r,includeFirst){
    const id=idOf[r];
    const {type}=candidates[id];
    if(weights&&weights[type]===0){overQuota++;return;}
    if(weights)weights[type]--;
    selected.push(id);
    if(includeFirst)cover(C[r]);
    for(let j=R[r];j!==r;j=R[j])cover(C[j]);
    search();
    for(let j=L[r];j!==r;j=L[j])uncover(C[j]);
    if(includeFirst)uncover(C[r]);
    selected.pop();
    if(weights)weights[type]++;
  }
  function search(){
    nodes++;
    peak=Math.max(peak,selected.length);
    if(nodes>=maxNodes || (nodes%16===0 && Date.now()-start>=budget)){state='limit';return;}
    if(R[0]===0){
      assert.equal(selected.length,q*(q-2));
      if(weights)assert(weights.every(x=>x===0));
      solution=selected.map(i=>decode(candidates[i]));
      state='completed';
      return;
    }
    let c=R[0];
    for(let j=R[c];j;j=R[j])if(degree[j]<degree[c])c=j;
    const tree=[c];
    if(weights)trace.push(tree);
    if(!degree[c])return;
    cover(c);
    for(let r=D[c];r!==c;r=D[r]){
      if(weights && weights[candidates[idOf[r]].type]>0)tree.push(idOf[r]);
      visit(r,false);
      if(state)break;
    }
    uncover(c);
  }

  if(weights){
    const counts=data.vectors.map(v=>v.capacity/q);
    const active=counts.map((_,i)=>i).filter(i=>weights[i]);
    const forced=active.reduce((a,b)=>counts[a]<=counts[b]?a:b);
    const first=candidates.flatMap((line,i)=>line.type===forced && line.b===0 ?
      [firstData+i*linePairs]:[]);
    assert.equal(first.length,counts[forced]);
    for(const r of first){
      rootIds.push(idOf[r]);
      rootTries++;
      visit(r,true);
      if(state)break;
    }
  }else search();

  if(!state && weights){
    fs.writeFileSync('group-lift-trace-'+group+'-'+restriction+'.json',
      JSON.stringify({group,restriction,rootIds,trace}));
  }
  if(solution){
    const full=affineClasses(q,[...old,...solution]);
    fs.writeFileSync('group-exact-plane-'+group+'-'+restriction+'.json',JSON.stringify({q,full}));
  }
  return {group,restriction,candidates:candidates.length,columns,status:state||'exhausted',
    rootTries,nodes,peak,overQuota,ms:Date.now()-start};
}

const [group,restriction,budget,maxNodes]=process.argv.slice(2);
console.log(JSON.stringify(solve(group,restriction,Number(budget),Number(maxNodes))));


