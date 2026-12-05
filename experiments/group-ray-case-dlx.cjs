'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const {groupTable,transversals}=require('./group12-transversals.cjs');

function solve(group,k,ms,maxNodes,single) {
  const table=groupTable(group);
  const rays=transversals(table).result;
  const {orbits,pair}=JSON.parse(fs.readFileSync('group-ray-orbits-'+group+'.json','utf8'));
  const q=table.length;
  const points=Array.from({length:q*q},(_,i)=>i);
  const oldSymbols=table.flat();
  const pairColumn=new Int32Array(q**4);
  const primary=[];
  let columns=0;
  for(const p of points)for(let u=p+1;u<q*q;u++){
    if(p%q===u%q||Math.floor(p/q)===Math.floor(u/q)||oldSymbols[p]===oldSymbols[u])continue;
    pairColumn[p*q*q+u]=++columns;
    if(p<k)primary.push(columns);
  }
  assert.equal(primary.length,k*(q-1)*(q-2));
  const first=columns+1;
  const perLine=q*(q-1)/2;
  const total=first+rays.length*k*perLine;
  const L=new Int32Array(total),R=new Int32Array(total);
  const U=new Int32Array(total),D=new Int32Array(total);
  const C=new Int32Array(total),Id=new Int32Array(total);
  const deg=new Int32Array(first);
  for(let c=0;c<first;c++)L[c]=R[c]=U[c]=D[c]=c;
  const ring=[0,...primary];
  for(const [i,c] of ring.entries()){
    L[c]=ring[(i+ring.length-1)%ring.length];
    R[c]=ring[(i+1)%ring.length];
  }
  const decode=id=>{
    const ray=rays[Math.floor(id/k)];
    const b=id%k;
    return ray.map((c,r)=>r*q+table[c][b]);
  };
  let at=first;
  for(let id=0;id<rays.length*k;id++){
    const line=decode(id);
    const anchor=at;
    for(const [i,p] of line.entries()) for(const u of line.slice(i+1)){
      const node=at++;
      const col=pairColumn[p*q*q+u];
      assert(col);
      C[node]=col;
      Id[node]=id;
      U[node]=U[col];
      D[U[col]]=node;
      D[node]=col;
      U[col]=node;
      deg[col]++;
      L[node]=node===anchor?anchor+perLine-1:node-1;
      R[node]=node===anchor+perLine-1?anchor:node+1;
    }
  }
  const cover=c=>{
    L[R[c]]=L[c];
    R[L[c]]=R[c];
    for(let i=D[c];i!==c;i=D[i])for(let j=R[i];j!==i;j=R[j]){
      U[D[j]]=U[j];
      D[U[j]]=D[j];
      deg[C[j]]--;
    }
  };
  const uncover=c=>{
    for(let i=U[c];i!==c;i=U[i])for(let j=L[i];j!==i;j=L[j]){
      deg[C[j]]++;
      U[D[j]]=D[U[j]]=j;
    }
    L[R[c]]=R[L[c]]=c;
  };

  function runOrbit({ray,size}) {
    const begin=Date.now();
    const selected=[];
    let state=null,solution,nodes=0,peak=0;
    function visit(r,withFirst){
      selected.push(Id[r]);
      if(withFirst)cover(C[r]);
      for(let j=R[r];j!==r;j=R[j])cover(C[j]);
      search();
      for(let j=L[r];j!==r;j=L[j])uncover(C[j]);
      if(withFirst)uncover(C[r]);
      selected.pop();
    }
    function search(){
      nodes++;
      peak=Math.max(peak,selected.length);
      if(nodes>=maxNodes || (nodes%16===0 && Date.now()-begin>=ms)){
        state='limit';
        return;
      }
      if(R[0]===0){
        assert.equal(selected.length,k*(q-2));
        solution=selected.map(decode);
        state='completed';
        return;
      }
      let c=R[0];
      for(let j=R[c];j;j=R[j])if(deg[j]<deg[c])c=j;
      if(!deg[c])return;
      cover(c);
      for(let r=D[c];r!==c;r=D[r]){
        visit(r,false);
        if(state)break;
      }
      uncover(c);
    }
    visit(first+ray*k*perLine,true);
    if(solution){
      const found=new Set();
      for(const line of solution){
        assert.equal(new Set(line).size,q);
        assert.equal(new Set(line.map(p=>p%q)).size,q);
        assert.equal(new Set(line.map(p=>oldSymbols[p])).size,q);
        assert(line[0]<k);
        for(const [i,a] of line.entries())for(const b of line.slice(i+1)){
          const c=pairColumn[a*q*q+b];
          assert(c&&!found.has(c));
          found.add(c);
        }
      }
      assert(primary.every(c=>found.has(c)));
    }
    return {group,k,pair,ray,size,status:state||'exhausted',nodes,peak,ms:Date.now()-begin,
      line:rays[ray].map(c=>c.toString(q)).join(''),solution};
  }
  const filtered=orbits.filter(item=>single===undefined||item.ray===Number(single));
  assert(filtered.length);
  const result=[];
  for(const item of filtered){
    const answer=runOrbit(item);
    result.push(answer);
    const {solution,...summary}=answer;
    console.log(JSON.stringify(summary));
  }
  fs.writeFileSync('ray-pencil-cases-'+group+'-'+k+(single===undefined?'':'-'+single)+'.json',
    JSON.stringify(result));
}
const [name,anchors,ms,nodes,ray]=process.argv.slice(2);
solve(name,Number(anchors),Number(ms),Number(nodes),ray);

