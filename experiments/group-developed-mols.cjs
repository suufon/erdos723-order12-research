'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {groupTable,transversals}=require('./group12-transversals.cjs');

function run(name) {
  const table=groupTable(name);
  const q=table.length;
  const ray=transversals(table).result;
  const mapped=ray.map(line=>Uint8Array.from(line));
  const inverse=table.map(row=>row.indexOf(0));
  const bitProduct=inverse.map(inv=>Uint16Array.from(table[inv],x=>1<<x));
  const forward=mapped.map(()=>[]);
  const neighbors=mapped.map(()=>[]);
  const degree=new Uint32Array(mapped.length);
  const start=Date.now();
  function compatible(a,b){
    let used=1;
    for(let r=1;r<q;r++){
      const bit=bitProduct[b[r]][a[r]];
      if(used&bit)return false;
      used|=bit;
    }
    return true;
  }
  let edges=0;
  for(let i=0;i<mapped.length;i++)for(let j=i+1;j<mapped.length;j++){
    if(compatible(mapped[i],mapped[j])){
      forward[i].push(j);
      neighbors[i].push(j);
      neighbors[j].push(i);
      degree[i]++;
      degree[j]++;
      edges++;
    }
  }
  const byDegree=new Map();
  for(const d of degree)byDegree.set(d,(byDegree.get(d)||0)+1);
  let max=0,witness=[];
  const counts=[];
  const root=[];
  const pencilStats=[];
  const masks=ray.map(line=>line.reduce((mask,c,r)=>r?mask|(1n<<BigInt(q*r+c)):mask,0n));
  const unjoined=Array.from({length:q*q},(_,p)=>p).filter(p=>p>=q&&p%q&&table[Math.floor(p/q)][p%q]);
  const bits=unjoined.map(p=>1n<<BigInt(p));
  const full=bits.reduce((a,b)=>a|b,0n);
  function intersect(a,b){
    let i=0,j=0;
    const result=[];
    while(i<a.length&&j<b.length){
      if(a[i]===b[j]){result.push(a[i]);i++;j++;}
      else if(a[i]<b[j])i++;
      else j++;
    }
    return result;
  }
  function pencil(common,used,depth){
    const stats=pencilStats[depth]??={cases:0,degreeEnough:0,coverFound:0,states:0};
    stats.cases++;
    if(common.length<q-2-depth)return;
    stats.degreeEnough++;
    const remaining=full^used;
    const helpers=bits.map(bit=>common.filter(i=>masks[i]&bit));
    function cover(rest,chosen){
      stats.states++;
      if(!rest)return chosen.slice();
      let pivot;
      for(const [p,bit] of bits.entries())if(rest&bit){
        const options=helpers[p].filter(i=>(masks[i]&rest)===masks[i]);
        if(!options.length)return;
        if(!pivot||options.length<pivot.length)pivot=options;
      }
      for(const i of pivot){
        chosen.push(i);
        const result=cover(rest^masks[i],chosen);
        chosen.pop();
        if(result)return result;
      }
    }
    const supplement=cover(remaining,[]);
    if(supplement){
      assert.equal(supplement.length,q-2-depth);
      assert.equal(supplement.reduce((acc,i)=>acc|masks[i],used),full);
      stats.coverFound++;
      stats.example??={developed:root.slice(),pencil:[...root,...supplement]};
    }
  }
  function visit(candidates,common,used){
    const depth=root.length;
    counts[depth]=(counts[depth]||0)+1;
    if(depth>max){max=depth;witness=root.slice();}
    if(depth)pencil(common,used,depth);
    for(const [i,x] of candidates.entries()){
      root.push(x);
      assert(!(used&masks[x]));
      visit(intersect(candidates.slice(i+1),forward[x]),intersect(common,neighbors[x]),used|masks[x]);
      root.pop();
    }
  }
  visit([...mapped.keys()],[...mapped.keys()],0n);
  assert(witness.every((x,i)=>witness.slice(i+1).every(y=>compatible(mapped[x],mapped[y]))));

  // Direct class verification on the affine point set, independent of the edge formula.
  const fixed=[
    Array.from({length:q},(_,r)=>Array.from({length:q},(_,c)=>r*q+c)),
    Array.from({length:q},(_,c)=>Array.from({length:q},(_,r)=>r*q+c)),
    Array.from({length:q},(_,s)=>table.flatMap((row,r)=>row.flatMap((x,c)=>x===s?[r*q+c]:[]))),
  ];
  const developed=witness.map(i=>Array.from({length:q},(_,b)=>ray[i].map((c,r)=>r*q+table[c][b])));
  const {checkAffineClasses}=require('./triangle-sat.cjs');
  checkAffineClasses(q,[...fixed,...developed]);
  const record={name,vertices:mapped.length,edges,counts,max,
    maxMols:1+max,pencilStats,degree:[...byDegree].sort((a,b)=>a[0]-b[0]),
    belowNine:degree.filter(d=>d<9).length,
    witness:witness.map(i=>ray[i].map(x=>x.toString(12)).join('')),
    ms:Date.now()-start};
  fs.writeFileSync('group-developed-'+name+'.json',JSON.stringify(record));
  return record;
}
for(const name of process.argv.slice(2)) console.log(JSON.stringify(run(name)));


