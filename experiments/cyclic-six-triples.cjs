'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const range=n=>Array.from({length:n},(_,i)=>i);

function build(order, mode, callback) {
  const n=order*order;
  const points=range(n);
  const rounds=order*order/2-3*order/2+1;
  assert(Number.isInteger(rounds)&&rounds>0&&n%3===0);
  const symbol=p=>(Math.floor(p/order)+p%order)%order;
  const adjacent=(p,r)=>Math.floor(p/order)!==Math.floor(r/order)&&p%order!==r%order&&symbol(p)!==symbol(r);
  const edges=[];
  const lookup=new Map();
  for(const p of points)for(let r=p+1;r<n;r++)if(adjacent(p,r)){
    lookup.set(p*n+r,edges.length);
    edges.push([p,r]);
  }
  const triangles=[];
  for(const [a,b] of edges)for(let c=b+1;c<n;c++)if(adjacent(a,c)&&adjacent(b,c)){
    triangles.push({points:[a,b,c],edges:[[a,b],[a,c],[b,c]].map(([p,r])=>lookup.get(p*n+r))});
  }
  assert.equal(edges.length,rounds*n);
  let variables=0,clauses=0;
  const keep=(lits)=>{clauses++;callback?.(lits);};
  const newVar=()=>++variables;
  let indicator=[];
  function one(lits) {
    assert(lits.length);
    keep(lits);
    if(lits.length<=4){
      for(const [i,a] of lits.entries())for(const b of lits.slice(i+1))keep([-a,-b]);
      return;
    }
    let last=newVar();
    keep([-lits[0],last]);
    for(const term of lits.slice(1,-1)){
      const next=newVar();
      keep([-term,next]);
      keep([-last,next]);
      keep([-term,-last]);
      last=next;
    }
    keep([-lits[lits.length-1],-last]);
  }
  const invol=mode==='invol';
  const flip=p=>order*((Math.floor(p/order)+order/2)%order)+p%order;
  const imageEdges=edges.map(([a,b])=>{
    if(!invol)return undefined;
    const x=flip(a),y=flip(b);
    return lookup.get(Math.min(x,y)*n+Math.max(x,y));
  });
  assert(!invol||(order%2===0&&rounds%2===0&&imageEdges.every((e,i)=>e!==i)));
  const colors=range(mode==='cover'?1:invol?rounds/2:rounds);
  const representatives=edges.flatMap((_,i)=>!invol||i<imageEdges[i]?[i]:[]);
  const edgeClass=edges.map((_,i)=>invol?Math.min(i,imageEdges[i]):i);
  const edgesIn=edges.map(()=>[]);
  const pointIn=colors.map(()=>points.map(()=>[]));
  const apex=colors.map(()=>points.map(()=>[]));
  const apexNeighbors=points.filter(p=>adjacent(0,p));
  const minimumOwn=new Map(apexNeighbors.map((p,i)=>[p,i]));
  for(const [t,triangle] of triangles.entries())for(const k of colors){
    const [a,b]=triangle.points;
    const m=a===0?minimumOwn.get(b):null;
    if(m!==null&&mode!=='cover'&&(m<k||(!invol&&m>2*k)))continue;
    const quotient=triangle.edges.map(e=>edgeClass[e]);
    if(new Set(quotient).size!==3)continue;
    const id=newVar();
    indicator.push({id,t,k});
    for(const edge of quotient)edgesIn[edge].push(id);
    for(const p of triangle.points)pointIn[k][p].push(id);
    if(m!==null)apex[k][m].push(id);
  }
  for(const e of representatives)one(edgesIn[e]);
  if(mode!=='cover'){
    for(const byPoint of pointIn)for(const allowed of byPoint)one(allowed);
    for(const [k,byMin] of apex.entries()){
      const flags=byMin.map(group=>{
        if(!group.length)return 0;
        const x=newVar();
        for(const id of group)keep([-id,x]);
        return x;
      });
      if(k>0){
        for(const [i,a] of flags.entries())if(a)
          for(const b of apex[k-1].slice(i).flat())keep([-a,-b]);
      }
    }
  }
  return {n,rounds,triangles,edges,indicator,variables,clauses,imageEdges,flip};
}

const [command,o,mode,path]=process.argv.slice(2);
const order=Number(o);
assert(['cover','resolve','invol'].includes(mode));
if(command==='write'){
  const {variables,clauses}=build(order,mode);
  const output=['p cnf '+variables+' '+clauses];
  const {n,rounds,triangles,edges}=build(order,mode,lits=>output.push(lits.join(' ')+' 0'));
  fs.writeFileSync(path,output.join('\n')+'\n');
  console.log({order,n,rounds,triangles:triangles.length,edges:edges.length,variables,clauses});
}else if(command==='verify'){
  const data=build(order,mode);
  const solution=new Set(fs.readFileSync(path,'utf8').split(/\r?\n/).filter(row=>row.startsWith('v '))
    .flatMap(row=>row.slice(2).trim().split(/\s+/).map(Number)));
  const choices=data.indicator.filter(x=>solution.has(x.id));
  const edgeUse=data.edges.map(()=>0);
  const visits=range(data.rounds).map(()=>range(data.n).map(()=>0));
  for(const {t,k} of choices){
    const tr=data.triangles[t];
    for(const e of tr.edges)edgeUse[e]++;
    for(const p of tr.points)visits[k][p]++;
    if(mode==='invol'){
      for(const e of tr.edges)edgeUse[data.imageEdges[e]]++;
      for(const p of tr.points)visits[k+data.rounds/2][data.flip(p)]++;
    }
  }
  assert(edgeUse.every(x=>x===1));
  if(mode==='resolve')assert(visits.every(row=>row.every(x=>x===1)));
  console.log({verified:true,order,mode,triples:choices.length*(mode==='invol'?2:1),rounds:mode==='cover'?undefined:data.rounds});
}else throw new Error('Unknown command');


