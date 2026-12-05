'use strict';

const assert = require('node:assert/strict');
const {writeFileSync,readFileSync} = require('node:fs');
const setup = () => require('highs')();
const {groupTable,transversals} = require('./group12-transversals.cjs');
const range=n=>Array.from({length:n},(_,i)=>i);

function compute(table, lines) {
  const q=table.length;
  const ids=range(q);
  const inv=ids.map(x=>table[x].indexOf(0));
  const pairs=[];
  const index=new Map();
  for (const a of ids.slice(1)) for (const b of ids.slice(1)) if (table[a][b]) {
    index.set(q*a+b,pairs.length);
    pairs.push([a,b]);
  }

  // Use every oriented difference, then keep exactly one from each reverse pair.
  const keep=pairs.map(([a,b],i)=>i<=index.get(q*inv[a]+inv[b]));
  const profiles=new Map();
  const typeIds=[];
  for (const line of lines) {
    const full=Array(pairs.length).fill(0);
    for (const r of ids) for (const s of ids) if (r!==s) {
      const a=table[inv[r]][s];
      const b=table[line[s]][inv[line[r]]];
      const i=index.get(q*a+b);
      assert.notEqual(i,undefined);
      full[i]++;
    }
    assert.equal(full.reduce((a,b)=>a+b,0),q*(q-1));
    assert(full.every((m,i)=>m===full[index.get(q*inv[pairs[i][0]]+inv[pairs[i][1]])]));
    const coefficients=full.filter((_,i)=>keep[i]);
    const key=coefficients.join(',');
    const old=profiles.get(key);
    if (old) old.capacity+=q;
    else profiles.set(key,{coefficients,capacity:q,sample:line,index:profiles.size});
    typeIds.push(profiles.get(key).index);
  }
  return {q,pairs:pairs.filter((_,i)=>keep[i]),vectors:[...profiles.values()],typeIds};
}

function verifyGroupCertificate(data,weights,scale) {
  const {q,vectors,pairs}=data;
  assert.equal(weights.length,vectors.length);
  assert.equal(weights.reduce((a,b)=>a+b,0),q*(q-2)/scale);
  for(const [i,v] of vectors.entries()) assert(Number.isInteger(weights[i]) &&
    weights[i]>=0 && scale*weights[i]<=v.capacity);
  for(const i of pairs.keys()) {
    assert.equal(vectors.reduce((sum,v,j)=>sum+v.coefficients[i]*scale*weights[j],0),q*q);
  }
}


function automorphisms(table) {
  const q=table.length;
  const all=range(q);
  function closure(gens) {
    const found=new Set([0]);
    for(const x of found) for(const g of gens) found.add(table[x][g]);
    return found;
  }
  const gens=[];
  let reached=closure(gens);
  while(reached.size<q) {
    const best=all.filter(x=>!reached.has(x)).map(x=>[x,closure([...gens,x])])
      .reduce((a,b)=>a[1].size>=b[1].size?a:b);
    gens.push(best[0]);
    reached=best[1];
  }
  const found=[];
  function test(images) {
    const map=Array(q).fill(null);
    const pending=[0];
    map[0]=0;
    for(const x of pending) for(const [i,g] of gens.entries()) {
      const next=table[x][g];
      const y=table[map[x]][images[i]];
      if(map[next]===null) {
        map[next]=y;
        pending.push(next);
      } else if(map[next]!==y) return;
    }
    if(new Set(map).size!==q) return;
    assert(all.every(a=>all.every(b=>map[table[a][b]]===table[map[a]][map[b]])));
    found.push(map);
  }
  function expose(images) {
    if(images.length===gens.length) test(images);
    else for(const a of all.slice(1)) expose([...images,a]);
  }
  expose([]);
  return found;
}

function symmetricProfiles(data,table,swap,order) {
  const q=data.q;
  const inv=table.map(row=>row.indexOf(0));
  const lookup=new Map();
  for(const [i,[a,b]] of data.pairs.entries()) {
    lookup.set(q*a+b,i);
    lookup.set(q*inv[a]+inv[b],i);
  }
  let maps=automorphisms(table);
  if(order){
    const generator=maps.find(map=>map.some((x,i)=>x!==i)&&map.every((_,i)=>{
      let x=i;
      for(let k=0;k<order;k++)x=map[x];
      return x===i;
    }));
    assert(generator);
    maps=[generator];
  }
  const actions=maps.map(map=>data.pairs.map(([a,b])=>lookup.get(q*map[a]+map[b])));
  if(swap) actions.push(data.pairs.map(([a,b])=>lookup.get(q*b+a)));
  const byKey=new Map(data.vectors.map((v,j)=>[v.coefficients.join(','),j]));
  const visited=new Set();
  const vectors=[];
  for(const seed of data.vectors.keys()) {
    if(visited.has(seed)) continue;
    const indices=new Set([seed]);
    for(const i of indices) for(const action of actions) {
      const v=data.vectors[i];
      const permuted=action.map(j=>v.coefficients[j]);
      const key=permuted.join(',');
      assert(byKey.has(key));
      const destination=byKey.get(key);
      assert.equal(v.capacity,data.vectors[destination].capacity);
      indices.add(destination);
    }
    for(const i of indices) visited.add(i);
    const coefficients=data.pairs.map((_,j)=>[...indices].reduce((s,i)=>s+data.vectors[i].coefficients[j],0));
    vectors.push({coefficients,capacity:data.vectors[seed].capacity,qty:indices.size,
      expanded:[...indices]});
  }
  return {...data,vectors};
}

function cplex(data, integer, scale, supportCut) {
  const {q,pairs,vectors}=data;
  const sum=terms=>terms.length ? terms.join(' + ') : '0';
  const cuts=[];
  if(supportCut){
    const outside=new Set(supportCut.missing);
    const allMembers= (v,i)=>v.expanded || [i];
    const root=vectors.findIndex((v,i)=>allMembers(v,i).includes(supportCut.forced));
    assert(root>=0);
    const terms=vectors.flatMap((v,i)=>{
      const count=allMembers(v,i).filter(j=>outside.has(j)).length;
      return count ? [(q*(q-2)/scale)*count+' x'+i] : [];
    });
    assert(terms.length);
    cuts.push(' lift: '+terms.join(' + ')+' - x'+root+' >= 0');
  }
  return [
    'Minimize',' obj: 0 x0','Subject To',
    ' qty: '+sum(vectors.map((v,i)=>(v.qty || 1)+' x'+i))+' = '+q*(q-2)/scale,
    ...pairs.map((_,i)=>' p'+i+': '+sum(vectors.flatMap((v,j)=>
      v.coefficients[i] ? [v.coefficients[i]+' x'+j] : []))+' = '+q*q/scale),
    ...cuts,
    'Bounds',...vectors.map((v,i)=>' 0 <= x'+i+' <= '+v.capacity/scale),
    ...(integer ? ['Generals',...vectors.map((_,i)=>' x'+i)] : []),
    'End',
  ].join('\n');
}

async function run(group, seconds, mode) {
  const table=groupTable(group);
  const data=compute(table,transversals(table).result);
  const small=mode.startsWith('sym') ? symmetricProfiles(data,table,mode.startsWith('symall'),Number(mode.match(/^sym([23])$/)?.[1])) : data;
  const scale=mode==='orbit' ? 12 : 1;
  const highs=await setup();
  const cut=mode.endsWith('cut') ?
    JSON.parse(readFileSync('group-lift-cut-'+group+'.json','utf8')) : undefined;
  const lp=mode.endsWith('lp');
  const model=cplex(small,!lp,scale,cut);
  writeFileSync('group-difference-'+group+'-'+mode+'.lp',model);
  const {Status,Columns}=highs.solve(model,{output_flag:false,time_limit:seconds,
    threads:1,mip_rel_gap:0});
  const weights=data.vectors.map(()=>0);
  for(const [i,v] of small.vectors.entries()) for(const j of v.expanded || [i]) {
    weights[j]=Math.round(Columns?.['x'+i]?.Primal??0);
  }
  if(lp) {
    const decimals=data.vectors.map(()=>0);
    for(const [i,v] of small.vectors.entries()) for(const j of v.expanded || [i]) {
      decimals[j]=Columns?.['x'+i]?.Primal??0;
    }
    const denominator=Array.from({length:10000},(_,i)=>i+1)
      .find(d=>decimals.every(x=>Math.abs(d*x-Math.round(d*x))<1e-6));
    if(Status!=='Optimal'||!denominator){
      console.log(JSON.stringify({group,mode,status:Status,verified:false}));
      return;
    }
    const numerators=decimals.map(x=>Math.round(x*denominator));
    assert.equal(numerators.reduce((a,b)=>a+b,0),denominator*data.q*(data.q-2));
    assert(numerators.every((x,i)=>x>=0&&x<=denominator*data.vectors[i].capacity));
    for(const i of data.pairs.keys())assert.equal(data.vectors.reduce((sum,v,j)=>
      sum+v.coefficients[i]*numerators[j],0),denominator*data.q**2);
    writeFileSync('group-difference-'+group+'-'+mode+'.json',
      JSON.stringify({group,denominator,numerators}));
    console.log(JSON.stringify({group,mode,status:Status,denominator,verified:true}));
    return;
  }
  let exact=false;
  try {
    verifyGroupCertificate(data,weights,scale);
    if(cut && weights[cut.forced])assert(cut.missing.some(i=>weights[i]));
    exact=true;
    writeFileSync('group-difference-'+group+'-'+mode+'.json',JSON.stringify({group,scale,weights}));
  } catch(error) {
    if (Status==='Optimal') throw error;
  }
  console.log(JSON.stringify({group,mode,rows:data.pairs.length+1,profiles:data.vectors.length, solverVariables:small.vectors.length,
    status:Status,populated:weights.filter(Boolean).length,verified:exact}));
}
if (require.main === module || process.argv[1] === 'cli') {
const [cmd,group, mode='integer',seconds='20']=process.argv.slice(2);

function signedLattice(data, scale) {
  const {q,pairs,vectors}=data;
  const rows=pairs.length+1;
  let i=0;
  const columns=vectors.map(v=>[1,...v.coefficients].map(BigInt));
  const original=columns.map(col=>col.slice());
  const pivots=[];
  const abs=a=>a<0n ? -a : a;
  let operations=0;
  for (let r=0;r<rows;r++) {
    for (;;) {
      let best=-1;
      for (let j=i;j<columns.length;j++) {
        if (columns[j][r] && (best===-1||abs(columns[j][r])<abs(columns[best][r]))) best=j;
      }
      if (best===-1) break;
      [columns[best],columns[i]]=[columns[i],columns[best]];
      const basis=columns[i];
      const pivot=basis[r];
      for (let j=i+1;j<columns.length;j++) {
        const col=columns[j];
        const k=col[r]/pivot;
        if (!k) continue;
        for (let row=r;row<rows;row++) col[row]-=k*basis[row];
        operations++;
      }
      if (columns.slice(i+1).some(col=>col[r])) continue;
      if (pivot<0n) for(let row=r;row<rows;row++) basis[row]=-basis[row];
      for (let j=0;j<i;j++) {
        const col=columns[j];
        let k=col[r]/basis[r];
        if(col[r]<0n && col[r]%basis[r]) k--;
        if(!k) continue;
        for (let row=r;row<rows;row++) col[row]-=k*basis[row];
        operations++;
      }
      pivots.push(r);
      i++;
      break;
    }
  }
  assert(columns.slice(i).every(col=>col.every(x=>x===0n)));

  function reduce(input) {
    const v=input.slice();
    for(const [i,r] of pivots.entries()){
      const basis=columns[i];
      if(v[r]%basis[r]) return {row:r,pivot:basis[r].toString(),residue:(v[r]%basis[r]).toString()};
      const k=v[r]/basis[r];
      for(let j=r;j<rows;j++) v[j]-=k*basis[j];
    }
    if(v.some(Boolean)) {
      const r=v.findIndex(Boolean);
      return {row:r,pivot:'0',residue:v[r].toString()};
    }
    return null;
  }
  assert(original.every(col=>!reduce(col)));
  const rhs=[q*(q-2)/scale,...pairs.map(()=>q*q/scale)].map(BigInt);
  return {rank:i,rows,profiles:vectors.length, obstruction:reduce(rhs),
    pivots:pivots.map((r,j)=>columns[j][r].toString()),operations};
}

if(cmd==='lattice'){
  const data=compute(groupTable(group),transversals(groupTable(group)).result);
  console.log(JSON.stringify({group, mode, ...signedLattice(data,mode==='orbit'?12:1)}));
} else if(cmd==='verify'){
  const data=compute(groupTable(group),transversals(groupTable(group)).result);
  const certificate=JSON.parse(readFileSync('group-difference-'+group+'-'+mode+'.json','utf8'));
  verifyGroupCertificate(data,certificate.weights,certificate.scale);
  console.log(JSON.stringify({group,mode,status:'verified',profiles:data.vectors.length}));
} else {
  run(group,Number(seconds),mode).then(()=>process.exit(0),error=>{console.error(error);process.exit(1);});
}
}
module.exports={compute,verifyGroupCertificate,automorphisms};




