
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {groupTable,transversals}=require('./group12-transversals.cjs');
const {automorphisms}=require('./group-difference-mip.cjs');
const range=n=>Array.from({length:n},(_,i)=>i);

function computeOrbitCases(name) {
  const table=groupTable(name);
  const q=table.length;
  const ranks=range(q);
  const cells=range(q*q);
  const inverse=table.map(row=>row.indexOf(0));
  const permutations=[
    [[0,1,2],false],[[1,2,0],false],[[2,0,1],false],
    [[1,0,2],true],[[0,2,1],true],[[2,1,0],true],
  ];
  const oldClasses=p=>{
    const r=Math.floor(p/q),c=p%q;
    return [r,c,table[r][c]];
  };
  const joined=(p,s)=>{
    const a=oldClasses(p),b=oldClasses(s);
    return a.some((x,i)=>x===b[i]);
  };
  const base=automorphisms(table).flatMap(phi=>permutations.map(([permutation,rev])=>
    cells.map(p=>{
      const [r,c,s]=oldClasses(p);
      const triple=[r,c,inverse[s]];
      const a=triple[permutation[0]],b=triple[permutation[1]];
      return q*phi[rev?inverse[a]:a]+phi[rev?inverse[b]:b];
    })));
  assert.equal(new Set(base.map(map=>map.join(','))).size,base.length);
  for (const map of base) {
    assert.equal(map[0],0);
    assert.equal(new Set(map).size,cells.length);
    for(const p of cells) for(let s=p+1;s<cells.length;s++){
      assert.equal(joined(p,s),joined(map[p],map[s]));
    }
  }
  const lines=transversals(table).result;
  const index=new Map(lines.map((line,i)=>[line.join(','),i]));
  function mapRay(side,symmetry) {
    const ray=lines[side];
    const permutation=Array(q);
    for (const [r,c] of ray.entries()) {
      const p=symmetry[r*q+c];
      permutation[Math.floor(p/q)]=p%q;
    }
    const image=index.get(permutation.join(','));
    assert.notEqual(image,undefined);
    return image;
  }
  const summaries=[];
  const viable=cells.filter(p=>!joined(0,p));
  const representatives=new Set(viable);
  while(representatives.size){
    const p=representatives.values().next().value;
    const a=Math.floor(p/q),b=p%q;
    const pairOrbit = new Set(base.flatMap(map=>{
      const image=map[p];
      const r=Math.floor(image/q),c=image%q;
      return [image,q*inverse[r]+inverse[c]];
    }));
    for(const image of pairOrbit) assert(!joined(0,image));
    for(const x of pairOrbit) representatives.delete(x);
    const translate=t=>{
      const r=Math.floor(t/q),c=t%q;
      return q*table[a][r]+table[c][b];
    };
    const stabilizer=base.flatMap(map=>{
      const choices=[];
      if(map[p]===p)choices.push(map);
      if(translate(map[p])===0)choices.push(map.map(translate));
      return choices;
    });
    for(const map of stabilizer){
      assert((map[0]===0&&map[p]===p)||(map[0]===p&&map[p]===0));
    }
    const rays=lines.flatMap((line,i)=>line[a]===b?[i]:[]);
    const fallback=new Set(rays);
    const orbits=[];
    while(fallback.size){
      const ray=fallback.values().next().value;
      const orbit=new Set(stabilizer.map(map=>mapRay(ray,map)));
      assert(orbit.has(ray));
      for(const image of orbit)assert(fallback.delete(image));
      orbits.push({ray,size:orbit.size});
    }
    summaries.push({point:p,pair:[a,b],pairsRepresented:pairOrbit.size,
      stabilizer:stabilizer.length,rays:rays.length,orbits});
  }
  return summaries.sort((a,b)=>a.orbits.length-b.orbits.length||a.rays-b.rays||a.point-b.point);
}

for(const group of process.argv.slice(2)){
  const result=computeOrbitCases(group);
  const chosen=result[0];
  console.log(JSON.stringify({group,chosen,all:result.map(p=>({pair:p.pair,pairsRepresented:p.pairsRepresented,rays:p.rays,orbits:p.orbits.length,stabilizer:p.stabilizer}))}));
  fs.writeFileSync('group-ray-orbits-'+group+'.json',JSON.stringify({group,...chosen}));
}

