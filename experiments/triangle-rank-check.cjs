'use strict';
const assert=require('node:assert/strict');

function homogeneousTriples(q) {
  const result=[];
  for(let pivot=0;pivot<3;pivot++){
    for(let suffix=0;suffix<q**(2-pivot);suffix++){
      result.push(Array.from({length:3},(_,i)=>{
        if(i<pivot)return 0;
        if(i===pivot)return 1;
        return Math.floor(suffix/q**(2-i))%q;
      }));
    }
  }
  return result;
}

function rankModulo(matrix, p) {
  const rows=matrix.map(r=>r.slice());
  const mod=v=>((v%p)+p)%p;
  let rank=0;
  for(let j=0;j<rows[0].length;j++){
    const pivot=rows.findIndex((row,i)=>i>=rank&&row[j]);
    if(pivot<0)continue;
    [rows[rank],rows[pivot]]=[rows[pivot],rows[rank]];
    let inverse=1;
    while(mod(inverse*rows[rank][j])!==1)inverse++;
    for(let col=j;col<rows[0].length;col++)rows[rank][col]=mod(rows[rank][col]*inverse);
    for(let i=rank+1;i<rows.length;i++){
      const multiple=rows[i][j];
      if(!multiple)continue;
      for(let col=j;col<rows[i].length;col++)rows[i][col]=mod(rows[i][col]-multiple*rows[rank][col]);
    }
    rank++;
  }
  return rank;
}

function auditChart(q) {
  const triples=homogeneousTriples(q);
  const incident=(point,line)=>point.reduce((sum,x,i)=>sum+x*line[i],0)%q===0;
  const chart=triples.filter(t=>t.every(Boolean));
  const pencils=Array.from({length:3},(_,d)=>triples.filter(l=>l[d]===0&&
    l.every((val,i)=>i===d||val!==0)));
  const coordinate=chart.map(p=>pencils.map(L=>L.findIndex(l=>incident(p,l))));
  const B=chart.map(p=>chart.map(l=>Number(incident(p,l))));
  const omitted=chart.map((_,j)=>Array.from({length:3},(_,d)=>{
    const used=new Set(coordinate.flatMap((c,i)=>B[i][j]?[c[d]]:[]));
    assert.equal(used.size,q-2);
    return pencils[d].findIndex((_,t)=>!used.has(t));
  }));

  const isLatinChart=coordinates=>{
    for(let d=0;d<3;d++)for(let e=d+1;e<3;e++){
      assert.equal(new Set(coordinates.map(a=>a[d]+','+a[e])).size,(q-1)**2);
    }
  };
  isLatinChart(coordinate);
  isLatinChart(omitted);
  const overlap=(x,y)=>x.reduce((sum,value,i)=>sum+value*y[i],0);
  for(let r=0;r<B.length;r++){
    assert.equal(B[r].reduce((s,b)=>s+b,0),q-2);
    for(let d=0;d<3;d++)for(let t=0;t<q-1;t++){
      const mapped=B[r].reduce((sum,b,j)=>sum+b*Number(omitted[j][d]===t),0);
      assert.equal(mapped,1-Number(coordinate[r][d]===t));
    }
    for(let s=0;s<=r;s++){
      const share=coordinate[r].some((v,d)=>v===coordinate[s][d]);
      assert.equal(overlap(B[r],B[s]),r===s?q-2:share?0:1);
    }
  }
  const observed=rankModulo(B,q);
  const expected=1+3*(q-2)+(q-2)*(q-3)/2;
  assert.equal(observed,expected);
  return {q, matrix:B.length, rank:observed};
}

for(const q of [3,5,7,11])console.log(auditChart(q));

