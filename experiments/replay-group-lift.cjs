'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {groupTable,transversals}=require('./group12-transversals.cjs');
const {compute,verifyGroupCertificate}=require('./group-difference-mip.cjs');

function replay(group,restriction,ignoreQuota) {
  const table=groupTable(group);
  const lines=transversals(table).result;
  const data=compute(table,lines);
  const certificate=JSON.parse(fs.readFileSync('group-difference-'+group+'-'+restriction+'.json','utf8'));
  verifyGroupCertificate(data,certificate.weights,certificate.scale);
  const limits=certificate.weights.map(x=>ignoreQuota && x ? 120 : x*certificate.scale);
  const proof=JSON.parse(fs.readFileSync('group-lift-trace-'+group+'-'+restriction+'.json','utf8'));
  const {rootIds,trace}=proof;
  assert.equal(proof.group,group);
  assert.equal(proof.restriction,restriction);
  const q=table.length;
  const ranks=Array.from({length:q},(_,i)=>i);
  const bits=Array.from({length:q*q},(_,p)=>1n<<BigInt(p));
  const covered=table.flat();
  const columns=[null];
  const index=new Map();
  const byPair=[null];
  for(const p of bits.keys())for(let s=p+1;s<bits.length;s++){
    if(p%q===s%q||Math.floor(p/q)===Math.floor(s/q)||covered[p]===covered[s])continue;
    index.set(p*q*q+s,columns.length);
    columns.push(bits[p]|bits[s]);
    byPair.push([]);
  }
  const outsideByPair = new Map(ignoreQuota ? trace.map(([column])=>[column,[]]) : []);
  const rescue=new Set();
  const candidates=[];
  for(const [lineId,line] of lines.entries()){
    const type=data.typeIds[lineId];
    if(!limits[type] && !ignoreQuota)continue;
    for(const b of ranks){
      const pointIndices=line.map((c,r)=>q*r+table[c][b]);
      const id=candidates.length;
      const candidate={type,b,mask:pointIndices.reduce((acc,p)=>acc|bits[p],0n)};
      for(const [i,p] of pointIndices.entries())for(const s of pointIndices.slice(i+1)){
        const c=index.get(p*q*q+s);
        assert(c);
        if(limits[type])byPair[c].push(id);
        else outsideByPair.get(c)?.push(candidate);
      }
      if(limits[type])candidates.push(candidate);
    }
  }
  assert(rootIds.length);
  const forced=candidates[rootIds[0]].type;
  assert(limits[forced]>0);
  const required=candidates.flatMap((value,id)=>value.type===forced&&value.b===0?[id]:[]);
  const order=list=>[...list].sort((a,b)=>a-b);
  assert.deepEqual(order(rootIds),required);
  let at=0;
  let peak=0;
  const selected=[];
  function checkFrom(id){
    const line=candidates[id];
    assert(limits[line.type]>0);
    selected.push(line.mask);
    peak=Math.max(peak,selected.length);
    limits[line.type]--;
    const [c,...children]=trace[at++];
    const pair=columns[c];
    assert(pair);
    assert(selected.every(mask=>(pair&mask)!==pair));
    const admissible=candidate=>selected.every(chosen=>{
      const same=chosen&candidate.mask;
      return !(same&(same-1n));
    });
    const expected=byPair[c].filter(id=>limits[candidates[id].type]>0&&admissible(candidates[id]));
    assert.deepEqual(order(children),expected);
    for(const candidate of outsideByPair.get(c)||[])if(admissible(candidate))rescue.add(candidate.type);
    for(const child of children)checkFrom(child);
    limits[line.type]++;
    selected.pop();
  }
  for(const id of rootIds)checkFrom(id);
  assert.equal(at,trace.length);
    if(ignoreQuota){
    const missing=[...rescue].sort((a,b)=>a-b);
    assert(missing.every(i=>!certificate.weights[i]));
    fs.writeFileSync('group-lift-cut-'+group+'-'+restriction+'.json',JSON.stringify({group,forced,missing,branches:at}));
  }
  return {group,restriction,ignoreQuota,forced,rescue:rescue.size,branches:at,roots:rootIds.length,peak,candidates:candidates.length};
}
const [g,m,ignore]=process.argv.slice(2);
console.log(JSON.stringify(replay(g,m,ignore==="support")));



