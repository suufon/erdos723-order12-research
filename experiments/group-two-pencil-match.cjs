'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const {groupTable, transversals} = require('./group12-transversals.cjs');

const range = n => Array.from({length:n}, (_,i)=>i);
const pickBit = x => x & -x;
const hasTwo = x => Boolean(x & (x-1n));

function solve(group, b, ms, maxNodes, subset) {
  const table=groupTable(group);
  const q=table.length;
  const n=q*q;
  const rays=transversals(table).result;
  const rayCount=rays.length;
  const base=2*n;
  const contradiction=65535;
  assert(base+2*rayCount < contradiction);
  const orbitData=JSON.parse(fs.readFileSync('group-ray-orbits-'+group+'.json','utf8'));
  const set=subset===undefined?null:new Set(subset.split(',').map(Number));
  const cases=orbitData.orbits.filter(c=>!set||set.has(c.ray));
  assert(cases.length);
  assert(b>0&&b<n);
  const bRow=Math.floor(b/q), bCol=b%q;
  const shared=bRow>0&&bCol>0&&table[bRow][bCol]!==0;
  if(shared)assert.equal(b,q*orbitData.pair[0]+orbitData.pair[1]);

  const rayBits=rays.map((_,i)=>1n<<BigInt(i));
  const lookup=new Map(rayBits.map((bit,i)=>[bit,i]));
  const all=(1n<<BigInt(rayCount))-1n;
  const pointBits=range(n).map(p=>1n<<BigInt(p));
  const pointByBit=new Map(pointBits.map((bit,p)=>[bit,p]));
  const anchors=[0,b];
  const lines=anchors.map(a=>rays.map(ray=>ray.map((c,r)=>
    q*table[Math.floor(a/q)][r]+table[c][a%q])));
  const symbols=table.flat();
  const masks=lines.map(pencil=>pencil.map(line=>line.reduce((s,p)=>s|pointBits[p],0n)));
  const through=anchors.map(()=>pointBits.map(()=>0n));
  for(const side of [0,1])for(const [id,line] of lines[side].entries()){
    for(const p of line)through[side][p]|=rayBits[id];
  }
  const initial=anchors.map((a,side)=>pointBits.reduce((set,bit,p)=>{
    const unjoined=Math.floor(p/q)!==Math.floor(a/q) && p%q!==a%q && symbols[p]!==symbols[a];
    if(unjoined)assert(through[side][p]);
    return unjoined?set|bit:set;
  },0n));
  const within=[[],[]];
  const cross=[[],[]];
  const disjoint=[[],[]];
  function prepare(side,id) {
    if(cross[side][id]!==undefined)return;
    let same=0n, meets=0n, twice=0n;
    for(const [i,p] of lines[side][id].entries()){
      if(p!==anchors[side])same|=through[side][p];
      const hits=through[1-side][p];
      meets|=hits;
      for(let j=i+1;j<q;j++)twice|=hits&through[1-side][lines[side][id][j]];
    }
    within[side][id]=all^same;
    cross[side][id]=all^twice;
    disjoint[side][id]=all^meets;
  }
  const digitBits=new Uint8Array(128);
  for(let i=0;i<16;i++) {
    let m=i;
    while(m){digitBits[i.toString(16).charCodeAt(0)]++;m&=m-1;}
  }
  function countUntil(mask,limit) {
    let count=0;
    if(limit<=12){
      for(let t=mask;t&&count<limit;t&=t-1n)count++;
      return count;
    }
    const string=mask.toString(16);
    for(let j=0;j<string.length&&count<limit;j++)count+=digitBits[string.charCodeAt(j)];
    return count;
  }

  function oneCase({ray,size}) {
    const t0=Date.now();
    const sameRay=shared ? masks[1].indexOf(masks[0][ray]) : -1;
    if(shared) assert(sameRay>=0);
    const chosen=[[ray],shared?[sameRay]:[]];
    const proof=[];
    let status=null, states=0, depth=0, parallelPivots=0, impossible=0, solution;
    prepare(0,ray);
    if(shared)prepare(1,sameRay);

    function visit(rem0,rem1,offer0,offer1,used0,used1) {
      states++;
      depth=Math.max(depth,chosen[0].length+chosen[1].length);
      if(states>=maxNodes||(states%64===0&&Date.now()-t0>=ms)){
        status='limit';
        return;
      }

      const rem=[rem0,rem1], offers=[offer0,offer1], used=[used0,used1];
      const pending=[[],[]];
      for(const owner of [0,1]){
        let maybeSecond=0n;
        for(const selected of chosen[owner]){
          if(shared && selected===(owner?sameRay:ray))continue;
          const zero=disjoint[owner][selected];
          const already=zero&used[1-owner];
          if(hasTwo(already)){
            proof.push(contradiction);
            impossible++;
            return;
          }
          if(already)offers[1-owner]&=~zero;
          else {
            offers[1-owner]&=~(maybeSecond&zero);
            maybeSecond|=zero;
            pending[owner].push(selected);
          }
        }
      }
      if(!(rem0|rem1)){
        assert(pending.every(side=>!side.length));
        solution=chosen.map(x=>x.slice());
        status='completed';
        return;
      }

      let best=Infinity;
      let pivot=null, which=null, side=null;
      function consider(code,s,options){
        if(!options){proof.push(code);return false;}
        if(best>1){
          const count=countUntil(options,best);
          if(count<best){best=count;pivot=options;which=code;side=s;}
        }
        return true;
      }
      for(const owner of [0,1])for(const id of pending[owner]){
        if(!consider(base+owner*rayCount+id,1-owner,offers[1-owner]&disjoint[owner][id]))return;
      }
      for(const s of [0,1])
        for(let rest=rem[s];rest;rest&=rest-1n){
          const point=pointByBit.get(pickBit(rest));
          if(!consider(s*n+point,s,offers[s]&through[s][point]))return;
        }
      assert(pivot&&Number.isInteger(which));
      if(which>=base)parallelPivots++;
      proof.push(which);
      while(pivot){
        const bit=pickBit(pivot);
        pivot^=bit;
        const id=lookup.get(bit);
        prepare(side,id);
        chosen[side].push(id);
        if(side===0)visit(rem0&~masks[0][id],rem1,offers[0]&within[0][id],
          offers[1]&cross[0][id],used0|bit,used1);
        else visit(rem0,rem1&~masks[1][id],offers[0]&cross[1][id],
          offers[1]&within[1][id],used0,used1|bit);
        chosen[side].pop();
        if(status)break;
      }
    }
    if(shared)visit(initial[0]&~masks[0][ray],initial[1]&~masks[1][sameRay],
      within[0][ray]&cross[1][sameRay],within[1][sameRay]&cross[0][ray],rayBits[ray],rayBits[sameRay]);
    else visit(initial[0]&~masks[0][ray],initial[1],within[0][ray],cross[0][ray],rayBits[ray],0n);
    if(solution){
      for(const [side,pencil] of solution.entries()){
        assert.equal(pencil.length,q-2);
        const pairs=pencil.map(i=>masks[side][i]&~pointBits[anchors[side]]);
        let sum=0n;
        for(const mask of pairs){assert(!(sum&mask));sum|=mask;}
        assert.equal(sum,initial[side]);
      }
      for(const id of solution[0]){
        if(shared && id===ray)continue;
        const meets=solution[1].map(j=>masks[0][id]&masks[1][j]);
        assert(meets.every(m=>!hasTwo(m)));
        assert.equal(meets.filter(m=>!m).length,1);
      }
    }
    if(!status) {
      assert.equal(proof.length,states);
      const buffer=Buffer.alloc(2*proof.length);
      proof.forEach((entry,i)=>buffer.writeUInt16LE(entry,2*i));
      fs.writeFileSync('group-match-proof-'+group+'-'+b+'-'+ray+'.bin',buffer);
    }
    return {ray,size,sharedRay: shared ? sameRay : undefined,status:status||'exhausted',states,depth,parallelPivots,impossible,
      ms:Date.now()-t0,solution};
  }

  const results=[];
  for(const candidate of cases){
    const outcome=oneCase(candidate);
    results.push(outcome);
    console.log(JSON.stringify({group,b,pair:orbitData.pair,...outcome}));
  }
  fs.writeFileSync('group-match-results-'+group+'-'+b+(subset===undefined?'':'-'+subset)+'.json',
    JSON.stringify({group,b,pair:orbitData.pair,results}));
}

const [g,b,ms,max,sub]=process.argv.slice(2);
solve(g,Number(b),Number(ms),Number(max),sub);


