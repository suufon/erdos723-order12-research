'use strict';
// Solver-free replay of the final rank-five support-34 quotient sieve.
const assert=require('node:assert/strict');
const {readFileSync}=require('node:fs');
const field=Array.from({length:243},(_,j)=>Array.from({length:5},(_,i)=>Math.floor(j/3**i)%3));
const codes=field.flatMap((v,j)=>v.find(Boolean)===1?[j]:[]);
const ids=new Set(codes);
const encode=v=>v.reduce((sum,a,i)=>sum+a*3**i,0);
const norm=v=>v.find(Boolean)===2?v.map(x=>2*x%3):v;
const asPoint=v=>encode(norm(v));
const add=(u,v,m=1)=>u.map((x,i)=>(x+m*v[i])%3);
const dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0)%3;
const orth=(p,f)=>dot(field[p],field[f])===0;
const sign=[0,1,-1];
const lex=a=>[...a].sort((x,y)=>x-y).join(',');
const keys=[1,3,9,27,81,4,10];
const witnessData=[[13,108,121,229],[27,81,108,189],[9,112,121,130],[27,81,108,189],[27,81,108,189],[27,81,108,189],[27,81,108,189],[27,81,108,189],[40,81,121,202],[7,52,63,70,81,88,133,144,151,169,214,225,232],[27,81,108,189],[27,81,108,189],[13,27,40,67,81,94,108,121,148,175,189,202,229],[1,120,121,241],[1,120,121,241],[1,9,10,19,111,112,120,121,129,130,223,232,241],[27,81,108,189],[13,27,40,67,81,94,108,121,148,175,189,202,229]];

function linesThroughPairs(A){
  const lines=new Map();
  for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
    const x=A[i],y=A[j], u=field[x],v=field[y];
    const line=[x,y,asPoint(add(u,v)),asPoint(add(u,v,2))];
    lines.set(lex(line),line);
  }
  return [...lines.values()];
}

function permitted(A) {
  const present=new Set(A);
  const secants=linesThroughPairs(A);
  let triples=0;
  const incidences=new Map(A.map(a=>[a,0]));
  for(const L of secants){
    const intersection=L.filter(p=>present.has(p));
    if(intersection.length===4)return false;
    if(intersection.length===3){
      triples++;
      for(const x of intersection)incidences.set(x,incidences.get(x)+1);
    }
  }
  if(triples<4||[...incidences.values()].some(value=>value>4))return false;
  return true;
}

function allCoordinates(A) {
  const Aset=new Set(A), output=new Set();
  for(const a of A){
    const v=field[a];
    const choices=[];
    for(const b of A){
      if(a===b)continue;
      for(const sign of [1,2]){
        const col=field[b].map(x=>x*sign%3);
        const c=asPoint(add(v,col));
        if(Aset.has(c))choices.push({b,col,c});
      }
    }
    for(const x of choices)for(const y of choices){
      if(x.b===y.b||x.c===y.b)continue;
      const rest=A.filter(p=>![a,x.b,x.c,y.b,y.c].includes(p));
      for(const r of rest)for(const s of rest)if(r!==s){
        for(const alpha of [1,2])for(const beta of [1,2]){
          const columns=[v,x.col,y.col,field[r].map(x=>x*alpha%3),field[s].map(x=>x*beta%3)];
          // Enumerate coordinates in the proposed basis, rather than performing elimination.
          const invert=new Map();
          for(let i=0;i<field.length;i++){
            const coordinates=field[i];
            const image=Array.from({length:5},(_,j)=>
              coordinates.reduce((sum,c,k)=>sum+c*columns[k][j],0)%3);
            invert.set(encode(image),coordinates);
          }
          if(invert.size!==243)continue;
          const transformed=A.map(p=>asPoint(invert.get(p)));
          assert.ok(keys.every(p=>transformed.includes(p)));
          output.add(lex(transformed));
        }
      }
    }
  }
  return output;
}

const normalized=new Set();
const free=[...ids].filter(x=>!keys.includes(x));
let cases=0;
for(let i=0;i<free.length;i++)for(let j=i+1;j<free.length;j++){
  const candidate=[...keys,free[i],free[j]];
  cases++;
  if(permitted(candidate))normalized.add(lex(candidate));
}
assert.equal(cases,6441);
assert.equal(normalized.size,719);
const orbits=JSON.parse(readFileSync('last-antipode-orbits.json','utf8'));
assert.equal(orbits.length,18);
for(const orbit of orbits){
  const zero=new Set(linesThroughPairs(orbit.A).flat());
  const full=[...ids].filter(f=>orbit.A.filter(a=>!orth(a,f)).length===1);
  assert.deepEqual([...ids].filter(p=>!zero.has(p)&&full.every(f=>!orth(p,f))),orbit.U);
  const images=allCoordinates(orbit.A);
  assert.equal(images.size,orbit.orbitSize);
  for(const img of images)assert.ok(normalized.delete(img));
}
assert.equal(normalized.size,0);

function verifyWitness(orbit,formIds) {
  const basis=[];
  let space=new Map([[0,[]]]);
  for(const f of formIds)if(!space.has(f)){
    basis.push(f);
    const extended=new Map();
    for(const [a,coords] of space)for(let b=0;b<3;b++)
      extended.set(encode(add(field[a],field[f],b)),[...coords,b]);
    space=extended;
  }
  const r=basis.length;
  assert.equal((space.size-1)/2,formIds.length);
  const coords=formIds.map(f=>space.get(f));
  const residueDirs=[...space.values()].filter(v=>v.find(Boolean)===1);
  const caps=new Map();
  for(const p of orbit.U){
    const image=encode(norm(basis.map(f=>dot(field[f],field[p]))));
    caps.set(image,(caps.get(image)??0)+1);
  }
  const evals=residueDirs.map(v=>({
    orthogonal:coords.flatMap((c,i)=>dot(v,c)===0?[i]:[]),
    signs:coords.map(c=>sign[dot(v,c)]),
    cap:caps.get(encode(v))??0,
  }));
  const choices=formIds.map(f=>{
    const t=orbit.A.filter(p=>dot(field[p],field[f])!==0).length;
    const active=orbit.U.filter(p=>dot(field[p],field[f])!==0).length;
    return [[18,0],[24,0],[27,1],[27,-1]].flatMap(([w,d])=>{
      const s=w-2*t;
      const lower=Math.max(1,16-(orbit.U.length-active),9*Math.abs(d));
      return s>=lower&&s<=Math.min(16,active)?[{s,d}]:[];
    });
  });
  const assign=[];
  let tested=0, viable=0;
  function visit(i){
    if(i!==formIds.length){
      for(const a of choices[i]){assign.push(a);visit(i+1);assign.pop();}
      return;
    }
    tested++;
    const active=assign.reduce((sum,a)=>sum+a.s,0)/(3**(r-1));
    if(!Number.isInteger(active)||16-active<0||16-active>(caps.get(0)??0))return;
    for(const e of evals){
      const size=active-e.orthogonal.reduce((sum,j)=>sum+assign[j].s,0)/(3**(r-2));
      const diff=27*e.signs.reduce((sum,b,j)=>sum+b*assign[j].d,0)/(3**r);
      if(!Number.isInteger(size)||!Number.isInteger(diff)||size<Math.abs(diff)
        ||size>e.cap||(size-diff)%2!==0)return;
    }
    viable++;
  }
  visit(0);
  assert.equal(viable,0);
  return {rank:r,tested};
}

console.log(JSON.stringify({cases,orbits:orbits.length,
  certificates:orbits.map((o,i)=>({index:i+1,...verifyWitness(o,witnessData[i])}))}));

