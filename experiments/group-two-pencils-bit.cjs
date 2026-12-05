'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {groupTable,transversals}=require('./group12-transversals.cjs');

function checker(group, b, ms, maxNodes, chosenCase) {
  const table=groupTable(group);
  const q=table.length;
  const {result:rays}=transversals(table);
  const {pair,orbits}=JSON.parse(fs.readFileSync('group-ray-orbits-'+group+'.json','utf8'));
  const caseSet=chosenCase===undefined?null:new Set(chosenCase.split(',').map(Number));
  const cases=orbits.filter(({ray})=>!caseSet||caseSet.has(ray));
  assert(cases.length);
  const powers=rays.map((_,i)=>1n<<BigInt(i));
  const rayIds=new Map(powers.map((bit,i)=>[bit,i]));
  const max=(1n<<BigInt(rays.length))-1n;
  const bitOf=Array.from({length:q*q},(_,i)=>1n<<BigInt(i));
  const offers=bitOf.map(()=>0n);
  const rowOrigin=bitOf[0];
  const originB=bitOf[b];
  const aMasks=[];
  const bMasks=[];
  for(const [i,line] of rays.entries()) {
    let a=0n, bMask=0n;
    for(const [r,c] of line.entries()) {
      const p=r*q+c;
      a|=bitOf[p];
      bMask|=bitOf[r*q+table[c][b]];
      if(r)offers[p]|=powers[i];
    }
    aMasks.push(a);
    bMasks.push(bMask);
  }
  const rem=offers.reduce((s,v,p)=>v?s|bitOf[p]:s,0n);
  const same=[];
  const cross=[[],[]];
  function along(ray) {
    if(same[ray]!==undefined)return same[ray];
    let ruled=0n;
    for(const [r,c] of rays[ray].entries()) if(r) ruled|=offers[r*q+c];
    same[ray]=max^ruled;
    return same[ray];
  }
  function compatible(side,ray) {
    if(cross[side][ray]!==undefined)return cross[side][ray];
    const own=(side?bMasks:aMasks)[ray];
    const other=side?aMasks:bMasks;
    let allowed=0n;
    for (const [i,mask] of other.entries()) {
      const common=own&mask;
      if(!(common&(common-1n))) allowed|=powers[i];
    }
    cross[side][ray]=allowed;
    return allowed;
  }
  const nibble=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];
  function countUntil(mask,limit) {
    if(limit<=16){
      let count=0;
      for(let m=mask;m && count<limit;m&=m-1n)count++;
      return count;
    }
    let count=0;
    for(const ch of mask.toString(16)) {
      count+=nibble[parseInt(ch,16)];
      if(count>=limit)return count;
    }
    return count;
  }
  const pointByBit=new Map(bitOf.map((value,i)=>[value,i]));
  const results=[];

  function run({ray,size}) {
    const begin=Date.now();
    let states=0,bestDepth=0,state=null,solution;
    const chosen=[[ray],[]];
    const pivots=[];
    function search(aLeft,bLeft,aOffers,bOffers) {
      states++;
      bestDepth=Math.max(bestDepth,chosen[0].length+chosen[1].length);
      if(states>=maxNodes || (states%64===0 && Date.now()-begin>=ms)){
        state='limit';
        return;
      }
      if((aLeft|bLeft)===0n){
        solution=chosen.map(lines=>lines.slice());
        state='completed';
        return;
      }
      let best=Infinity,pivot=null,selectedSide=null,selectedPoint=null;
      for(let side=0;side<2;side++) {
        const admissible=side?bOffers:aOffers;
        for(let pending=side?bLeft:aLeft;pending;pending&=pending-1n) {
          const point=pointByBit.get(pending&-pending);
          const options=offers[point]&admissible;
          if(!options){pivots.push(side*q*q+point);return;}
          if(best===1)continue;
          const count=countUntil(options,best);
          if(count<best) {
            best=count;
            pivot=options;
            selectedSide=side;
            selectedPoint=point;
          }
        }
      }
      pivots.push(selectedSide*q*q+selectedPoint);
      while(pivot){
        const sm=pivot & -pivot;
        pivot^=sm;
        const id=rayIds.get(sm);
        chosen[selectedSide].push(id);
        if(selectedSide===0)search(aLeft & ~aMasks[id],bLeft,aOffers&along(id),
          bOffers&compatible(0,id));
        else search(aLeft,bLeft & ~aMasks[id],aOffers&compatible(1,id),bOffers&along(id));
        chosen[selectedSide].pop();
        if(state)break;
      }
    }
    search(rem&~aMasks[ray],rem,along(ray),compatible(0,ray));
    if(solution){
      for(const [side,selected] of solution.entries()){
        assert.equal(selected.length,q-2);
        let union=0n;
        for(const id of selected){
          const line=aMasks[id]&~rowOrigin;
          assert(!(union&line));
          union|=line;
        }
        assert.equal(union,rem);
        if(side)assert(selected.every(id=>bMasks[id]&originB));
      }
      for(const a of solution[0])for(const c of solution[1]){
        const common=aMasks[a]&bMasks[c];
        assert(!(common&(common-1n)));
      }
    }
    if(!state){
      assert.equal(pivots.length,states);
      const trace=Buffer.alloc(2*pivots.length);
      pivots.forEach((entry,i)=>trace.writeUInt16LE(entry,2*i));
      fs.writeFileSync('group-two-pencil-proof-'+group+'-'+b+'-'+ray+'.bin',trace);
    }
    return {ray,size,states,bestDepth,status:state||'exhausted',ms:Date.now()-begin,solution};
  }
  for(const item of cases){
    const result=run(item);
    console.log(JSON.stringify({group,anchors:[0,b],pair,...result}));
    results.push(result);
  }
  fs.writeFileSync('group-two-pencil-bit-'+group+'-'+b+(chosenCase===undefined?'':'-'+chosenCase)+'.json',
    JSON.stringify({group,b,pair,results}));
}
const [g,b,ms,nodes,ray]=process.argv.slice(2);
checker(g,Number(b),Number(ms),Number(nodes),ray);


