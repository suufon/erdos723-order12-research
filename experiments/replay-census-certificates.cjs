'use strict';
const {readFileSync}=require('node:fs');

function checkLinearCertificate(model, cert) {
  const assigned=new Map(cert);
  if(assigned.size!==cert.length)return false;
  const sums=new Map();
  let rhs=0n;
  for(const row of model.split('\n').slice(3,-1)){
    const [,name,expression,relation,right]=/^\s*(\w+): (.+) (<=|>=|=) (-?\d+)$/.exec(row);
    if(!assigned.has(name))continue;
    const y=BigInt(assigned.get(name));
    assigned.delete(name);
    if(relation==='<='&&y<0n||relation==='>='&&y>0n)return false;
    const pieces=expression.match(/[+-]?\s*(?:\d+\s+)?[a-z]\d*/g)??[];
    if(pieces.join('').replace(/\s/g,'')!==expression.replace(/\s/g,''))return false;
    for(const part of pieces){
      const [,sign,mag,name]=/^\s*([+-]?)\s*(?:(\d+)\s+)?([a-z]\d*)\s*$/.exec(part);
      const x=BigInt(mag??'1')*(sign==='-'?-1n:1n);
      sums.set(name,(sums.get(name)??0n)+x*y);
    }
    rhs+=BigInt(right)*y;
  }
  if(assigned.size)return false;
  let floor=0n;
  for(const [v,c] of sums){
    if(v==='s'||c>=0n)continue;
    const caps={p:1210,u:121,v:18997,y:56};
    const scalarCaps={x0:17,x1:187,x2:5984,x3:8,x4:17,x5:93};
    const bound=caps[v[0]]??scalarCaps[v];
    if(bound===undefined)return false;
    floor+=c*BigInt(bound);
  }
  return floor>rhs;
}

function independentlyCountBranches(shape){
  const out=new Set();
  if(4*shape.a2+3*shape.Z-204>=45)throw new Error('Tail sizes need more cases');
  for(let n2=0;n2<=shape.a2;n2++)for(let n3=0;n3<=shape.Z;n3++){
    const excess=4*n2+3*n3-204;
    if(excess<0)continue;
    for(let n8=0;n8*32<=excess;n8++)for(let n7=0;n8*32+n7*21<=excess;n7++){
      for(let n6=0;n8*32+n7*21+n6*12<=excess;n6++){
        const n5=(excess-n8*32-n7*21-n6*12)/5;
        if(!Number.isInteger(n5))continue;
        const n4=(442-2*n2-3*n3-5*n5-6*n6-7*n7-8*n8)/4;
        if(!Number.isInteger(n4)||n4<0)continue;
        const n0=157-n2-n3-n4-n5-n6-n7-n8;
        if(n0<0)continue;
        out.add([n0,0,n2,n3,n4,n5,n6,n7,n8,0,0,0,0,0].join(','));
      }
    }
  }
  return out;
}

const stages=[
  ['signed-census.cjs','signed-census-results.json',false],
  ['signed-census-fours.cjs','signed-four-results.json',false],
  ['signed-census-higher.cjs','signed-higher-results.json',false],
  ['signed-census-fixed-sizes.cjs','signed-fixed-size-results.json',true],
];
for(const [script,path,fixed] of stages){
  const source=readFileSync(script,'utf8');
  const setup=source.slice(0,source.indexOf('async function main()'))
    .replace("const loadHighs = require('highs');","");
  const run=Function('require',setup+'\nreturn {localProfiles,withProjections,phaseOne};')(require);
  const profiles=run.localProfiles();
  const data=JSON.parse(readFileSync(path,'utf8'));
  let exact=0, branchProofs=0;
  function verify(item,shape,counts){
    const model=run.withProjections(profiles,shape,counts);
    return item.missing?model===null:!!model&&checkLinearCertificate(run.phaseOne(model),item.certificate);
  }
  for(const item of data){
    if(fixed){
      const complete=independentlyCountBranches(item.shape);
      for(const b of item.branches){
        if(!complete.delete(b.counts.join(',')))throw new Error('Unexpected or repeated branch');
        if(b.certified){
          if(!verify(b,item.shape,b.counts))throw new Error('Invalid line-size certificate');
          branchProofs++;
        }
      }
      if(complete.size)throw new Error('Missing line-size branch');
      if(item.certified&&item.branches.every(b=>b.certified))exact++;
    } else if(item.certified){
      if(!verify(item,item.shape,undefined))throw new Error('Invalid census certificate');
      exact++;
    }
  }
  console.log({script,exact,branchProofs,total:data.length});
}


