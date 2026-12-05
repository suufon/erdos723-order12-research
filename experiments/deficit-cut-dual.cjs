'use strict';
const assert = require('node:assert/strict');
const { readFileSync, writeFileSync } = require('node:fs');

function degreeIntervals(n, max) {
  const intervals = [];
  for (let d = 3; d <= max; d++) {
    if (!n[d]) continue;
    let minimum = Infinity, maximum = -Infinity;
    function go(j, excess, high) {
      if (j === 2) {
        const roots = 12*d-high;
        if (excess || roots < 0 || roots > n[2]) return;
        minimum = Math.min(minimum, roots);
        maximum = Math.max(maximum, roots);
        return;
      }
      const available = j*(max-j) < d-2 ? 0 : n[j] - +(j===d);
      for (let k=0;k<=available && k*(j-2)<=excess;k++) {
        go(j-1,excess-k*(j-2),high+k);
      }
    }
    go(max,d*(max-d),0);
    assert(Number.isFinite(minimum));
    intervals.push({ d, count:n[d], minimum, maximum });
  }
  return intervals;
}

function maxContribution(type, s, t, lhs, rhs, scale) {
  const w = type.d-2;
  let bound = -Infinity;
  const aStart = Math.max(0,type.minimum-t);
  const aEnd = Math.min(s,type.maximum);
  for (let a=aStart;a<=aEnd;a++) {
    const bMin=Math.max(0,type.minimum-a);
    const bMax=Math.min(t,type.maximum-a);
    const coefficient = scale*a-rhs*w;
    const b = coefficient > 0 ? bMax : bMin;
    bound = Math.max(bound, coefficient*b - lhs*w*a);
  }
  return bound;
}

function testSplit(intervals,n2,minRoot,s) {
  const t=n2-s, boundScale=4, wanted = boundScale*4*s*t;
  // lhs and rhs are signed multiples of 1/boundScale in the original bound.
  let best = Infinity, multipliers;
  const ranges = [[-80,112,4],[-80,112,1]];
  for(const [low,high,step] of ranges) {
    for(let lhs=low;lhs<=high;lhs+=step) {
      for(let rhs=low;rhs<=high;rhs+=step) {
        const budget = minRoot*(lhs*s+rhs*t);
        const objective = budget + intervals.reduce((sum,type) =>
          sum+type.count*maxContribution(type,s,t,lhs,rhs,boundScale),0);
        if (objective<best) {
          best=objective;
          multipliers=[lhs,rhs];
        }
        if (objective<wanted) return {s,t,excluded:true,wanted,bound:objective,multipliers};
      }
    }
  }
  return {s,t,excluded:false,wanted,bound:best,multipliers};
}

const [input,output]=process.argv.slice(2);
const file=JSON.parse(readFileSync(input,'utf8'));
const results=[];
for (const p of file.profiles.filter(profile=>profile.connectionWitness===null)) {
  const intervals=degreeIntervals(p.counts,file.deficit-12);
  const splits=[];
  for(let s=p.minimumComponent;s<=Math.floor(p.counts[2]/2);s++) {
    splits.push(testSplit(intervals,p.counts[2],2*(file.deficit-14),s));
  }
  const unresolved=splits.filter(s=>!s.excluded).map(s=>s.s);
  results.push({counts:p.counts,intervals,splits,unresolved});
  console.log(JSON.stringify({counts:p.counts,splits:splits.length,unresolved}));
}
if(output)writeFileSync(output,JSON.stringify(results,null,2)+'\n');
