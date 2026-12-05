
'use strict';
const assert=require('node:assert/strict');

function verifyTriangle(order) {
  const norm=[];
  for(let leading=0;leading<3;leading++){
    for(let tail=0;tail<order**(2-leading);tail++){
      norm.push(Array.from({length:3},(_,position)=>{
        if(position<leading)return 0;
        if(position===leading)return 1;
        return Math.floor(tail/order**(2-position))%order;
      }));
    }
  }
  const [u,v,w]=[[1,0,0],[0,1,0],[0,0,1]];
  const vertices=[u,v,w];
  const incident=(p,l)=>p.reduce((sum,x,i)=>sum+x*l[i],0)%order===0;
  const interior=norm.filter(p=>p.every(x=>x!==0));
  const pencils=vertices.map((v,i)=>norm.filter(l=>incident(v,l)&&
    vertices.every((other,j)=>i===j||!incident(other,l))));
  const mobile=norm.filter(l=>vertices.every(v=>!incident(v,l)));
  assert.equal(interior.length,(order-1)**2);
  assert.equal(mobile.length,interior.length);
  for(const pencil of pencils)assert.equal(pencil.length,order-1);
  const coords=interior.map(p=>pencils.map(pencil=>pencil.findIndex(l=>incident(p,l))));
  const projections=[0,1,2];
  for(const i of projections)for(const j of projections)if(i<j) {
    assert.equal(new Set(coords.map(c=>c[i]+','+c[j])).size,interior.length);
  }
  const blocks=mobile.map(l=>{
    const pointIndices=interior.flatMap((p,i)=>incident(p,l)?[i]:[]);
    assert.equal(pointIndices.length,order-2);
    const missing=projections.map(d=>{
      const hits=new Set(pointIndices.map(i=>coords[i][d]));
      assert.equal(hits.size,order-2);
      return pencils[d].findIndex((_,j)=>!hits.has(j));
    });
    return {pointIndices,missing};
  });
  for(let i=0;i<blocks.length;i++)for(let j=i+1;j<blocks.length;j++){
    const a=blocks[i],b=blocks[j];
    const common=a.pointIndices.filter(x=>b.pointIndices.includes(x)).length;
    const equalOmitted=a.missing.filter((x,k)=>x===b.missing[k]).length;
    assert.equal(common+equalOmitted,1);
  }
  return {order,pencils:pencils.map(l=>l.length),blocks:blocks.length,blockSize:order-2};
}
for(const order of [2,3,5,7,11])console.log(verifyTriangle(order));

