'use strict';
const assert = require('node:assert/strict');
const {groupTable, transversals} = require('./group12-transversals.cjs');
const {checkAffineClasses} = require('./triangle-sat.cjs');
const range=n=>Array.from({length:n},(_,i)=>i);

function complete(table, originRays, normalized) {
  const q=table.length;
  const ranks=range(q);
  const points=range(q*q);
  const bits=points.map(p=>1n<<BigInt(p));
  const asLine = pts => ({pts, mask:pts.reduce((m,p)=>m|bits[p],0n)});
  const all=(1n<<BigInt(q*q))-1n;
  const classes = [p => Math.floor(p/q), p => p%q, p => table[Math.floor(p/q)][p%q]]
    .map(f=>ranks.map(i=>points.filter(p=>f(p)===i)));
  const old=checkAffineClasses(q,classes);
  const rays=originRays.map(line=>asLine(line.map((c,r)=>r*q+c)));
  assert.equal(rays.length,q-2);
  let used=bits[0];
  for (const ray of rays) {
    assert.equal(ray.pts.length,q);
    assert(ray.pts.includes(0));
    assert(ray.pts.every(p=>ray.pts.every(u=>!old[p].has(u))));
    assert.equal(used & ray.mask, bits[0]);
    used |= ray.mask;
  }
  assert.equal(used,points.filter(p=>!old[0].has(p)).reduce((m,p)=>m|bits[p],0n));
  const candidates=rays.map(()=>[]);
  const full=(1<<rays.length)-1;
  for (const line of normalized) for (const b of ranks.slice(1)) {
    const candidate=asLine(line.map((c,r)=>r*q+table[c][b]));
    let seen=0;
    let valid=true;
    for (const [i,ray] of rays.entries()) {
      const overlap=ray.mask & candidate.mask;
      if (!overlap) continue;
      if (overlap & (overlap-1n)) {valid=false;break;}
      seen|=1<<i;
    }
    if (valid) {
      const missing=full^seen;
      assert(missing && !(missing&(missing-1)));
      candidates[31-Math.clz32(missing)].push(candidate);
    }
  }

  const coverage=candidates.map((opts,i)=> {
    const expect=all^rays[i].mask;
    const support=opts.reduce((m,line)=>m|line.mask,0n);
    assert.equal(support & rays[i].mask,0n);
    const missing=expect^support;
    return {lines:opts.length, unsupported:points.filter(p=>missing & bits[p])};
  });

  const axisPencils = ranks.slice(1).map(b=>{
    const options = candidates.map(group=>group.filter(line=>line.mask&bits[b]));
    function find(remaining, used, choice) {
      if (!remaining.length) return choice;
      const pivot = remaining.reduce((best,i)=>options[i].length<options[best].length?i:best);
      for (const line of options[pivot]) if ((line.mask&used)===bits[b]) {
        const found=find(remaining.filter(i=>i!==pivot),used|line.mask,[...choice,[pivot,line]]);
        if (found) return found;
      }
      return null;
    }
    const selected=find(range(rays.length),bits[b],[]);
    return {b,supported:options.map(group=>group.length),pencil:selected ?
      selected.sort((a,b)=>a[0]-b[0]).map(([,line])=>line.pts.map(p=>(p%q).toString(q)).join('')):
      undefined};
  });

  if (coverage.some(d=>d.unsupported.length)) return {status:'coverage failure',coverage,axisPencils};

  const stats=[];
  function allParallelFamilies(opts,i) {
    const byPoint=points.map(p=>opts.filter(line=>line.mask&bits[p]));
    const covers=[];
    let nodes=0;
    function search(remaining, selected) {
      nodes++;
      if (!remaining) {
        assert.equal(selected.length,q-1);
        covers.push([rays[i],...selected]);
        return;
      }
      let best;
      for (const [p,bit] of bits.entries()) {
        if (!(remaining & bit)) continue;
        const options=byPoint[p].filter(line=>(line.mask&remaining)===line.mask);
        if (!options.length) return;
        if (!best || options.length<best.length) best=options;
      }
      for (const line of best) search(remaining^line.mask,[...selected,line]);
    }
    search(all^rays[i].mask,[]);
    stats.push({i,nodes,covers:covers.length});
    return covers;
  }
  const choices=candidates.map(allParallelFamilies);
  if (choices.some(opts=>!opts.length)) return {status:'parallel class failure',coverage,stats};
  function orthogonal(first,second) {
    for (const a of first) for (const b of second) {
      const intersection=a.mask&b.mask;
      if (!intersection || intersection&(intersection-1n)) return false;
    }
    return true;
  }
  let attempts=0;
  function solve(remaining,selected) {
    attempts++;
    if (!remaining.length) return selected;
    const best=remaining.reduce((a,b)=>a.length<b.length?a:b);
    for (const candidate of best) {
      const next=remaining.filter(opts=>opts!==best)
        .map(opts=>opts.filter(c=>orthogonal(candidate,c)));
      const result=solve(next,[...selected,candidate]);
      if (result) return result;
    }
    return null;
  }

  const completion=solve(choices,[]);
  if (!completion) return {status:'pairwise class failure',coverage,stats,attempts};
  assert(checkAffineClasses(q,[...classes,...completion.map(c=>c.map(x=>x.pts))])
    .every(line=>line.size===q*q-1));
  return {status:'completed',coverage,stats,attempts};
}

function q7() {
  const q=7;
  const indices=range(q);
  const table=indices.map(r=>indices.map(c=>(r+c)%q));
  const normalized=[];
  function enumerate(r, cols, syms, selected) {
    if (r===q) {normalized.push(selected);return;}
    for (const c of indices) if (!(cols&(1<<c)) && !(syms&(1<<table[r][c]))) {
      enumerate(r+1, cols|(1<<c), syms|(1<<table[r][c]), [...selected,c]);
    }
  }
  enumerate(1,1,1,[0]);
  return complete(table,range(q-2).map(m=>indices.map(r=>(m+1)*r%q)),normalized);
}

const [group, ...ids]=process.argv.slice(2);
if (group==='q7') console.log(JSON.stringify(q7()));
else {
  const table=groupTable(group);
  const normalized=transversals(table).result;
  const rays=ids.map(id=>normalized[Number(id)]);
  const result=complete(table,rays,normalized);
  console.log(JSON.stringify({group,rays:rays.map(row=>row.map(c=>c.toString(12)).join('')),
    ...result}));
}


