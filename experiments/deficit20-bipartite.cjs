'use strict';
const assert = require('node:assert/strict');
const { readFileSync } = require('node:fs');

function rootNeighborCounts(n, d) {
  const maximumDefect = n.length-1;
  const result = new Set();
  function go(j,left,used) {
    if(j===2) {
      const roots=12*d-used;
      if(left===0 && roots>=0 && roots<=n[2]-+(d===2)) result.add(roots);
      return;
    }
    const cap=j*(maximumDefect-j)<d-2 ? 0 : n[j]-+(j===d);
    for(let k=0;k<=cap && k*(j-2)<=left;k++) {
      go(j-1,left-k*(j-2),used+k);
    }
  }
  go(maximumDefect,d*(maximumDefect-d),0);
  return [...result].sort((a,b)=>a-b);
}
function minDegreeSquares(n, edges) {
  const lo=Math.floor(edges/n), extra=edges%n;
  return n*lo*lo+extra*(2*lo+1);
}
function shapeCounts(a,b,edges) {
  const possible=new Set();
  // If all pairs on either side have a common neighbor, two values on
  // each side differ by an integer of magnitude at most one.
  for(let x=0;x<=a;x++) for(let y=0;y<=b;y++) for(let offset=-2;offset<=1;offset++) {
    const levels=[(a-x)*(b-y),x*(b-y)+y*(a-x),x*y];
    const zeros=levels[-offset]||0,ones=levels[1-offset]||0;
    for(let k=Math.max(0,edges-zeros);k<=Math.min(edges,ones);k++)possible.add(k);
  }
  return possible;
}
const {profiles,deficit}=JSON.parse(readFileSync(process.argv[2],'utf8'));
assert.equal(deficit,20);
let examined=0, smallBeforeShape=0, smallAfterShape=0;
const present=new Map(), eliminated=[];
for(const profile of profiles) {
  const n=profile.counts, edges=n[2];
  const possibleRootDegrees=rootNeighborCounts(n,2);
  const lower=2+Math.min(...possibleRootDegrees), upper=2+Math.max(...possibleRootDegrees);
  assert.equal(lower,profile.minimumDegree+2);
  for(let v=2;v<=deficit+1;v++) for(let a=1;a<=v-a;a++) {
    const b=v-a;
    if(edges>Math.min(a*b,13*a,13*b))continue;
    if(minDegreeSquares(a,edges)+minDegreeSquares(b,edges)>upper*edges)continue;
    if(lower===upper && (edges%a || edges%b || edges/a+edges/b!==upper))continue;
    if(v===deficit+1 && (a-b)**2!==v)continue;
    examined++;
    if(v<=18)smallBeforeShape++;
    const holes=a*b-edges;
    if(holes<Math.min(a,b) && v>upper) {
      // Each side contains a full-degree vertex; they share an edge.
      eliminated.push({a,b,edges,obstructing:'full-degree edge',counts:n});
      continue;
    }
    const commonA=holes<b || 2*(lower-a)>b;
    const commonB=holes<a || 2*(lower-b)>a;
    if(commonA && commonB) {
      const poss=shapeCounts(a,b,edges);
      const obstructing=n.findIndex((size,d)=>d>=3 && size>0 &&
        !rootNeighborCounts(n,d).some(count=>poss.has(count)));
      if(obstructing!==-1) {
        eliminated.push({a,b,edges,obstructing,counts:n});
        continue;
      }
    }
    if(v<=18)smallAfterShape++;
    const k=a+','+b;
    present.set(k,(present.get(k)||0)+1);
  }
}
assert.equal(smallBeforeShape,4);
assert.equal(smallAfterShape,0);
console.log(JSON.stringify({examined,smallBeforeShape,smallAfterShape,
  smallEliminated:eliminated.filter(p=>p.a+p.b<=18), remaining:[...present]}));
