'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {groupTable,transversals}=require('./group12-transversals.cjs');
const {automorphisms}=require('./group-difference-mip.cjs');
const weight=x=>x?1+weight(x&(x-1)):0;

function run(group){
  const table=groupTable(group);
  const q=table.length;
  const rank=Array.from({length:q},(_,i)=>i);
  const inverse=table.map(row=>row.indexOf(0));
  const lines=transversals(table).result;
  const lookup=new Map(lines.map((line,i)=>[line.join(','),i]));
  const maps=automorphisms(table);
  const pending=new Set(lines.keys());
  const representatives=[];
  while(pending.size){
    const id=pending.values().next().value;
    const orbit=new Set();
    for(const phi of maps) {
      const transformed=Array(q);
      for(const x of rank)transformed[phi[x]]=phi[lines[id][x]];
      for(const a of rank) {
        const target=inverse[transformed[a]];
        const candidate=rank.map(x=>table[transformed[table[a][x]]][target]);
        const image=lookup.get(candidate.join(','));
        assert.notEqual(image,undefined);
        orbit.add(image);
      }
    }
    assert(orbit.has(id));
    for(const member of orbit) assert(pending.delete(member));
    representatives.push({id,size:orbit.size});
  }

  const cells=Array.from({length:q*q},(_,i)=>i);
  const residual=cells.filter(p=>p>=q&&p%q&&table[Math.floor(p/q)][p%q]);
  const bit= cells.map(p=>1n<<BigInt(p));
  const full = residual.reduce((acc,p)=>acc|bit[p],0n);
  const lineMasks=lines.map(line=>line.reduce((acc,c,r)=>r?acc|bit[r*q+c]:acc,0n));
  const asMask=Array.from({length:1<<(q-1)},(_,i)=>i);
  const examined={};
  let largest=0;
  let witness;
  const metadata=[];
  const allowed=lines.map(line=>Uint8Array.from(line));
  const diff=inverse.map(inv=>Uint16Array.from(table[inv],x=>1<<inverse[x]));
  function pencil(root,candidates){
    const chosen=[];
    const points=residual.filter(p=>!(bit[p]&lineMasks[root]));
    const coverers=points.map(p=>candidates.filter(i=>lineMasks[i]&bit[p]));
    function visit(rest) {
      if(!rest)return chosen.slice();
      let best;
      for(const [i,p] of points.entries()) if(rest&bit[p]){
        const choices=coverers[i].filter(id=>(lineMasks[id]&rest)===lineMasks[id]);
        if(!choices.length)return;
        if(!best||choices.length<best.length)best=choices;
      }
      for(const id of best){chosen.push(id);const made=visit(rest^lineMasks[id]);if(made)return made;chosen.pop();}
    }
    const result=visit(full^lineMasks[root]);
    if(result){
      assert.equal(result.length,q-3);
      assert.equal(result.reduce((mask,i)=>mask|lineMasks[i],lineMasks[root]),full);
    }
    return result;
  }

  for(const {id,size} of representatives){
    const alpha=allowed[id];
    const frequencies=new Uint16Array(asMask.length);
    const support=new Uint16Array(lines.length);
    for(const [j,beta] of allowed.entries()){
      let once=0,repeated=0;
      for(let r=0;r<q;r++){
        const value=diff[beta[r]][alpha[r]];
        if(once&value)repeated|=value;
        once|=value;
      }
      const supported=once&~repeated;
      if(supported&1){
        support[j]=supported;
        frequencies[supported>>1]++;
      }
    }
    for(let j=0;j<q-1;j++)for(const m of asMask)if(!(m&(1<<j)))frequencies[m]+=frequencies[m|(1<<j)];
    let upper=0;
    for(const m of asMask)if(frequencies[m]>=q-3)upper=Math.max(upper,1+weight(m));
    metadata.push({id,size,upper});
    for(let count=upper;count>largest;count--){
      for(const m of asMask) if(1+weight(m)===count&&frequencies[m]>=q-3){
        const B=(m<<1)|1;
        const candidates=[...support.keys()].filter(i=>(support[i]&B)===B);
        assert.equal(candidates.length,frequencies[m]);
        const key=String(count);
        examined[key]=(examined[key]??0)+1;
        const output=pencil(id,candidates);
        if(output){
          largest=count;
          witness={root:id,parallel:rank.filter(b=>B&(1<<b)),pencil:[id,...output]};
          break;
        }
      }
    }
  }
  const record={group,representatives:representatives.length,
    maxByCount:Math.max(...metadata.map(x=>x.upper)),maxByFullPencil:largest,witness,examined,metadata};
  fs.writeFileSync('group-translate-bounds-'+group+'.json',JSON.stringify(record));
  const {metadata:ignored,...summary}=record;
  console.log(JSON.stringify(summary));
}

for(const group of process.argv.slice(2))run(group);

