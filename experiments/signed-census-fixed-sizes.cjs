// Necessary line packing conditions on PG(4, 3) for 34 nonzero labels.
'use strict';
const loadHighs = require('highs');
const { readFileSync, writeFileSync } = require('node:fs');
const basisLabels = [[1, 0], [0, 1], [1, 1], [1, 2]];
const states = [
  {type: 0, signs: []}, {type: 1, signs: [1]}, {type: 1, signs: [2]},
  {type: 2, signs: [1, 1]}, {type: 2, signs: [2, 2]}, {type: 3, signs: [1, 2]},
];
const choose2 = n => n * (n - 1) / 2;
const choose3 = n => n * (n - 1) * (n - 2) / 6;
const pairTypes = Array.from({length: 4}, (_, i) =>
  Array.from({length: 4 - i}, (_, j) => [i, i + j])).flat();

function localProfiles() {
  const profiles = new Map();
  const selected = [];
  function visit() {
    if (selected.length < 4) {
      for (const state of states) {
        selected.push(state);
        visit();
        selected.pop();
      }
      return;
    }
    const points = selected.flatMap(({type, signs}, direction) => signs.map(sign => ({
      direction, type, label: basisLabels[direction].map(x => x * sign % 3),
    })));
    if (points.length > 7) return;

    const colorCounts = Array.from({length: 4}, (_, type) =>
      selected.filter(state => state.type === type).length);
    const pairCounts = pairTypes.map(([i, j]) =>
      i === j ? choose2(colorCounts[i]) : colorCounts[i] * colorCounts[j]);
    let collinearTriples = 0;
    const triples = [];
    for (let i = 0; i < points.length; i++) {
      for (let j = i + 1; j < points.length; j++) {
        for (let k = j + 1; k < points.length; k++) {
          const p = [points[i], points[j], points[k]];
          if (new Set(p.map(x => x.direction)).size < 3) continue;
          collinearTriples++;
          if ([0, 1].some(axis => p.reduce((sum, x) => sum + x.label[axis], 0) % 3 !== 0)) continue;
          const incidence = [1, 2, 3].map(type => p.filter(x => x.type === type).length);
          // Use BigInt masks because Python-style point-pair indices go up to 48.
          const pairMask = 1n << BigInt(i * 7 + j) | 1n << BigInt(i * 7 + k)
            | 1n << BigInt(j * 7 + k);
          triples.push({incidence, pairMask});
        }
      }
    }

    const packs=triples.map(t=>({...t,kind:-1}));
    for(let i=0;i<points.length;i++){
      for(let j=i+1;j<points.length;j++){
        for(let k=j+1;k<points.length;k++){
          for(let l=k+1;l<points.length;l++){
            const indices=[i,j,k,l], labels=indices.map(x=>points[x]);
            if([0,1].some(axis=>labels.reduce((s,v)=>s+v.label[axis],0)%3!==0)) continue;
            const distinct = new Set(labels.map(x=>x.direction)).size;
            if(distinct!==2&&distinct!==3)continue;
            let pairMask=0n;
            for(let a=0;a<indices.length;a++)for(let b=a+1;b<indices.length;b++){
              pairMask |= 1n<<BigInt(indices[a]*7+indices[b]);
            }
            packs.push({incidence:[0,0,0],pairMask,kind:distinct===2?0:1});
          }
        }
      }
    }

    for(const size of [5,6]){
      const chosen=[];
      function larger(start){
        if(chosen.length < size){
          for(let i=start;i<=points.length-(size-chosen.length);i++){
            chosen.push(i);
            larger(i+1);
            chosen.pop();
          }
          return;
        }
        const labels=chosen.map(i=>points[i].label);
        if(new Set(labels.map(v=>v.join(','))).size!==size
           ||[0,1].some(i=>labels.reduce((sum,v)=>sum+v[i],0)%3!==0))return;
        let pairMask=0n;
        for(let a=0;a<size;a++)for(let b=a+1;b<size;b++){
          pairMask|=1n<<BigInt(chosen[a]*7+chosen[b]);
        }
        packs.push({incidence:[0,0,0],pairMask,kind:size-3});
      }
      larger(0);
    }

    function pack(index, used, incidence, fours) {
      if (index === packs.length) {
        const signature = [...pairCounts, collinearTriples, triples.length, ...incidence, ...fours];
        profiles.set(signature.join(','), signature);
        return;
      }
      const {incidence: next, pairMask,kind} = packs[index];
      pack(index + 1, used, incidence, fours);
      if ((used & pairMask) === 0n) {
        pack(index + 1, used | pairMask, incidence.map((x, i) => x + next[i]), fours.map((n,i)=>n+(i===kind?1:0)));
      }
    }
    pack(0, 0n, [0, 0, 0], [0,0,0,0]);
  }
  visit();
  return [...profiles.values()];
}

function buildModel(profiles, shape) {
  const same = shape.s2;
  const opposite = shape.a2;
  const singles = 34 - 2 * (same + opposite);
  const classes = [121 - singles - same - opposite, singles, same, opposite];
  const requirement = [6 * singles, 12 * same, 8 * opposite];
  const columns = profiles.filter(signature => pairTypes.every(([i, j], k) =>
    signature[k] === 0 || (i === j ? choose2(classes[i]) : classes[i] * classes[j]) > 0));
  const expr = row => columns.reduce((terms, signature, col) => {
    if (signature[row]) terms.push(signature[row] + ' p' + col);
    return terms;
  }, []).join(' + ');
  const lines = ['Maximize', ' slack: t', 'Subject To'];
  for (let row = 0; row < pairTypes.length; row++) {
    const [i, j] = pairTypes[row];
    const value = i === j ? choose2(classes[i]) : classes[i] * classes[j];
    const body = expr(row);
    if (body) lines.push(' pair' + row + ': ' + body + ' = ' + value);
    else if (value !== 0) throw new Error('Missing necessary pair type');
  }
  if (shape.T !== undefined) lines.push(' collinear: ' + expr(10) + ' = ' + shape.T);
  if (shape.Z !== undefined) lines.push(' signed: ' + expr(11) + ' <= ' + shape.Z);
  lines.push(' lines: ' + columns.map((_, i) => 'p' + i).join(' + ') + ' = 1210');
  for (let color = 0; color < requirement.length; color++) {
    if (!requirement[color]) continue;
    const left = expr(12 + color);
    lines.push(' pencil' + color + ': ' + (left ? left + ' - ' : '- ')
      + requirement[color] + ' t >= 0');
  }
  const int = process.argv.includes('--integer');
  if (int) lines.push('Generals', ...columns.map((_, i) => 'p' + i));
  lines.push('End');
  return lines.join('\n');
}



function phaseOne(modelText) {
  const rows = modelText.split('\n').slice(3, -1);
  const soft = ['Maximize', ' objective: - s', 'Subject To'];
  for (const row of rows) {
    const [,name,lhs,relation,rhs]=/^\s*(\w+): (.+) (<=|>=|=) (-?\d+)$/.exec(row);
    const adjusted=lhs.replace(/(?:\s[-+]\s|^[-+]\s)(\d+) t\b/, '');
    const effective=adjusted===lhs ? Number(rhs) : Number(rhs)+Number(
      /(?:\s[-+]\s|^[-+]\s)(\d+) t\b/.exec(lhs)[1]);
    if(relation!=='<=')soft.push(' a'+name+': '+(adjusted?adjusted+' + ':'')+'s >= '+effective);
    if(relation!=='>=')soft.push(' b'+name+': '+(adjusted?adjusted+' - ':'- ')+'s <= '+effective);
  }
  soft.push('End');
  return soft.join('\n');
}


const weights = [18, 21, 24, 27, 30, 33];
function localFootprints(colors) {
  const [a,b,z] = colors;
  let lines=[];
  for (let i=0;i<=Math.min(a,13);i++) {
    for (let j=0;j<=Math.min(b,13-i);j++) {
      if ((i-j)%3!==0) continue;
      if (a+b===18 && !(i+j===0 || i===1&&j===1 || i===3&&j===0 || i===0&&j===3)) continue;
      for(let k=0;k<=Math.min(z,13-i-j);k++) {
        if (i+j+k!==1) lines.push([i,j,k]);
      }
    }
  }

  for(let color=0;color<3;color++){
    if(!colors[color])continue;
    const totals=colors.map((c,i)=>c-(i===color?1:0));
    const stride=[(totals[1]+1)*(totals[2]+1), totals[2]+1, 1];
    const encode=counts=>counts.reduce((sum,x,i)=>sum+x*stride[i],0);
    const options=lines.filter(l=>l[color]>0)
      .map(l=>l.map((x,i)=>x-(i===color?1:0)));
    let active = [[0,0,0]];
    for(let count=0;count<12;count++){
      const next=[];
      const have=new Uint8Array(encode(totals)+1);
      for(const v of active)for(const option of options){
        const reached=v.map((x,i)=>x+option[i]);
        if(reached.some((x,i)=>x>totals[i]))continue;
        const state=encode(reached);
        if(have[state])continue;
        have[state]=1;
        next.push(reached);
      }
      active=next;
    }
    const have=new Set(active.map(encode));
    lines=lines.filter(line=>!line[color]||have.has(encode(
      totals.map((total,i)=>total-line[i]+(i===color?1:0))
    )));
  }
  return lines;
}
const cachedFootprints=new Map();
function candidateWords(shape) {
  const types=[];
  for(let index=0;index<weights.length;index++){
    if(!shape.W[index])continue;
    const weight=weights[index], z=34-weight;
    for(let b=0;b<=weight/2;b+=3){
      const a=weight-b;
      if (weight<27 && (b<27-weight || a*(27-weight)>13*b)) continue;
      if (z>0 && weight<3*(14-z)-Math.min(b,14-z)) continue;
      const reqOpp=b===0?0:Math.max(0,Math.ceil((6-z-Math.floor((b-1)/2))/2));
      if (reqOpp>1 || reqOpp===1 && b>shape.a2 || 34-a<shape.a2) continue;
      const word=[a,b,z], key=word.join(',');
      if(!cachedFootprints.has(key))cachedFootprints.set(key,localFootprints(word));
      const lines=cachedFootprints.get(key);
      if(lines.length)types.push({word,index,lines,imbalance:a-b,radius:34-a});
    }
  }
  return types;
}


function fourSecantProjectionCounts() {
  const fives=Array.from({length:3**5},(_,i)=>Array.from({length:5},(_,j)=>Math.floor(i/3**j)%3));
  const forms=fives.filter(v=>v.find(Boolean)===1);
  const representatives=[
    [[1,0,0],[2,0,0],[0,1,0],[0,2,0]], // two opposite pairs
    [[1,0,0],[1,0,0],[0,1,0],[1,2,0]], // repeated equal pair
    [[1,0,0],[0,1,0],[0,0,1],[2,2,2]], // rank three
  ];
  const count=new Map();
  representatives.forEach((labels,index)=>{
    for(const f of forms){
      const values=labels.map(v=>v.reduce((x,d,i)=>x+d*f[i],0)%3);
      const pos=values.filter(x=>x===1).length, neg=values.filter(x=>x===2).length;
      const key=[Math.max(pos,neg),Math.min(pos,neg),4-pos-neg].join(',');
      if(!count.has(key))count.set(key,[0,0,0]);
      count.get(key)[index]++;
    }
  });
  return count;
}
const fourCounts=fourSecantProjectionCounts();

function largerSecantTraces(sizes) {
  const all=Array.from({length:243},(_,i)=>Array.from({length:5},(_,j)=>Math.floor(i/3**j)%3));
  const key=v=>v.reduce((sum,x,i)=>sum+x*3**i,0);
  const units=Array.from({length:5},(_,j)=>3**j);
  const forms=all.filter(f=>f.find(Boolean)===1);
  const dot=all.map(v=>forms.map(f=>v.reduce((t,x,i)=>t+x*f[i],0)%3));
  const direction=all.map(v=>key(v.find(Boolean)===2?v.map(x=>2*x%3):v));
  const result=new Map();

  for(const size of sizes) {
    for(let rank=2;rank<=Math.min(5,size-1);rank++){
      const initial=units.slice(0,rank);
      const max=3**rank;
      const nonbasis=Array.from({length:max-1},(_,j)=>j+1).filter(x=>!initial.includes(x));
      const pick=initial.slice();
      function complete(start) {
        if(pick.length<size-1){
          if(nonbasis.length-start<size-1-pick.length)return;
          for(let i=start;i<nonbasis.length;i++){
            pick.push(nonbasis[i]);
            complete(i+1);
            pick.pop();
          }
          return;
        }
        const last=key(initial.map((_,i)=>(3-pick.reduce((sum,v)=>sum+all[v][i],0)%3)%3));
        if(!last||pick.includes(last))return;
        const labels=[...pick,last];
        const opposites=size-new Set(labels.map(x=>direction[x])).size;
        const counts=new Map();
        for(let f=0;f<forms.length;f++){
          let plus=0,minus=0;
          for(const label of labels){
            if(dot[label][f]===1)plus++;
            if(dot[label][f]===2)minus++;
          }
          const measure=[Math.max(plus,minus),Math.min(plus,minus),size-plus-minus].join(',');
          counts.set(measure,(counts.get(measure)??0)+1);
        }
        const encoded=JSON.stringify([size,rank===2,opposites,[...counts].sort()]);
        result.set(encoded,{size,rankTwo:rank===2,opposites,counts});
      }
      complete(0);
    }
  }
  return [...result.values()];
}
const bigTraces=largerSecantTraces([5,6,7,8]);


function withProjections(local, shape, lineCounts) {
  const model=buildModel(local,shape);
  const base=model.split('\n').slice(0,-1);
  const rows=[];
  const add=(name,terms,relation,rhs)=>{
    const clean=terms.filter(([c])=>c!==0);
    if(!clean.length){
      if((relation==='='&&rhs!==0)||(relation==='>='&&rhs>0)||(relation==='<='&&rhs<0))
        rows.push(' '+name+': x0 - x0 '+relation+' '+rhs);
      return;
    }
    const body=clean.map(([c,v],i)=>{
      const prefix=c<0?'- ':i===0?'':'+ ';
      return prefix+Math.abs(c)+' '+v;
    }).join(' ');
    rows.push(' '+name+': '+body+' '+relation+' '+rhs);
  };
  const types=candidateWords(shape);
  const histogram=(index)=>types.flatMap((t,i)=>t.index===index?[[1,'u'+i]]:[]);
  for(let i=0;i<shape.W.length;i++){
    if(shape.W[i]&&!histogram(i).length)return null;
    add(' hist'+i,histogram(i),'=',shape.W[i]);
  }
  const directionPairs=shape.s2+shape.a2;
  add('energy',types.map((t,i)=>[t.imbalance**2,'u'+i]),'=',81*(34+2*directionPairs-4*shape.a2));
  add('near',types.flatMap((t,i)=>t.radius<=10?[[1,'u'+i]]:[]),'<=',6);
  add('short',types.flatMap((t,i)=>t.radius<9?[[1,'u'+i]]:[]),'<=',1);
  const cube=types.map((t,i)=>{
    const A=68-3*weights[t.index];
    return [A**3-9*A*t.imbalance**2,'u'+i];
  });
  add('cube', [...cube,[-24*243,'x2']],'=',4*243*34-4*34**3);
  add('opp',[[1,'x0']],'<=',shape.a2);
  add('siglow',[[1,'x2']],'>=',shape.Zmin);
  add('sighigh',[[1,'x2']], '<=',shape.Z);
  const link=base.find(line=>/^\s*signed:/.test(line));
  const terms=[...link.matchAll(/(\d+) (p\d+)/g)].map(match=>[Number(match[1]),match[2]]);
  add('signedexact',[...terms,[-1,'x2']],'=',0);

  const simplePairs=[[0,0],[0,1],[0,2],[1,1],[1,2],[2,2]];
  const observations=[
    {pattern:i=>i[0]===0&&i[1]===0&&i[2]===2,coef:40,variable:'x0'},
    {pattern:i=>i[0]===1&&i[1]===1&&i[2]===0,coef:81,variable:'x0'},
    {pattern:i=>i[0]===0&&i[1]===0&&i[2]===3,coef:13,variable:'x1'},
    {pattern:i=>i[0]===1&&i[1]===1&&i[2]===1,coef:81,variable:'x1'},
    {pattern:i=>i[0]===3||i[1]===3,coef:27,variable:'x1',size:3},
    ...[...fourCounts].map(([key,counts])=>({
      pattern:i=>[Math.max(i[0],i[1]),Math.min(i[0],i[1]),i[2]].join(',')===key,
      size:4,
      four:counts,
    })),

    ...[5,6,7,8].flatMap(size=>{
      const keys=new Set();
      for(let i=0;i<=size;i++)for(let j=0;j<=Math.min(i,size-i);j++){
        if((i-j)%3===0)keys.add([i,j,size-i-j].join(','));
      }
      return [...keys].map(key=>({
        pattern:i=>[Math.max(i[0],i[1]),Math.min(i[0],i[1]),i[2]].join(',')===key,
        size,
        large:bigTraces.flatMap((t,j)=>t.size===size&&t.counts.has(key)?[[-t.counts.get(key),'y'+j]]:[])
      }));
    }),
  ].map(x=>({...x,terms:[]}));
  let lineId=0;
  for(let i=0;i<types.length;i++){
    const {word,lines:available}=types[i];
    const lines=available.filter(l=>lineCounts[l.reduce((a,b)=>a+b,0)]>0);
    const names=lines.map(()=> 'v'+lineId++);
    add('count'+i,[[ -157,'u'+i],...names.map(v=>[1,v])],'=',0);
    for(let color=0;color<3;color++) {
      add('pencil'+i+'_'+color,[[-13*word[color],'u'+i],...lines.map((l,j)=>[l[color],names[j]])],'=',0);
      add('small'+i+'_'+color,[[-6*word[color],'u'+i],...lines.map((l,j)=>{
        const size=l.reduce((a,b)=>a+b,0);
        return [(size===2?2:size===3?1:0)*l[color],names[j]];
      })],'>=',0);
    }
    for(let size=0;size<lineCounts.length;size++){
      if(!lineCounts[size])continue;
      const terms=lines.flatMap((line,j)=>line.reduce((a,b)=>a+b,0)===size?[[1,names[j]]]:[]);
      add('formsize'+i+'_'+size,[...terms,[-lineCounts[size],'u'+i]],'=',0);
    }
    for(let q=0;q<simplePairs.length;q++){
      const [c,d]=simplePairs[q], count=c===d?choose2(word[c]):word[c]*word[d];
      const expression=lines.map((l,j)=>[c===d?choose2(l[c]):l[c]*l[d],names[j]]);
      add('pairs'+i+'_'+q,[[-count,'u'+i],...expression],'=',0);
    }
    for(let j=0;j<lines.length;j++){
      const line=lines[j], size=line.reduce((a,b)=>a+b,0);
      for(const o of observations){
        if ((!o.size || o.size===size)&&o.pattern(line))o.terms.push([1,names[j]]);
      }
    }
  }
  observations.forEach((v,i)=>add('special'+i,[...v.terms,...(v.large?v.large:v.four?
    v.four.map((count,j)=>[-count,'x'+(3+j)]):[[-v.coef,v.variable]])],'=',0));
  const totals=[121-34+shape.s2+shape.a2,34-2*(shape.s2+shape.a2),shape.s2,shape.a2];
  const columns = local.filter(signature=>pairTypes.every(([i,j],k)=>
    signature[k]===0||(i===j?choose2(totals[i]):totals[i]*totals[j])>0));
  for(let type=0;type<2;type++) {
    const link=columns.flatMap((p,i)=>p[15+type]?[[p[15+type],'p'+i]]:[]);
    add('quartet'+type,[...link,[-1,'x'+(3+type)]],'=',0);
  }

  for(const size of [5,6]){
    const packing=columns.flatMap((p,i)=>p[12+size]?[[p[12+size],'p'+i]]:[]);
    const traces=bigTraces.flatMap((t,j)=>t.size===size&&t.rankTwo?[[-1,'y'+j]]:[]);
    add('linksize'+size,[...packing,...traces],'=',0);
  }
  const pairUses=bigTraces.flatMap((t,j)=>t.opposites?[[t.opposites,'y'+j]]:[]);

  add('pairuse',[[1,'x0'],[2,'x3'],...pairUses], '=',shape.a2);
  add('n2exact',[[1,'x0']],'=',lineCounts[2]);
  add('n3exact',[[1,'x1']],'=',lineCounts[3]);
  add('n4exact',[[1,'x3'],[1,'x4'],[1,'x5']],'=',lineCounts[4]);
  for(const size of [5,6,7,8]){
    const terms=bigTraces.flatMap((t,j)=>t.size===size?[[1,'y'+j]]:[]);
    add('allsize'+size,terms,'=',lineCounts[size]??0);
  }
  add('equaluse',[[1,'x4']], '<=',shape.s2);
  // Pair-packing columns record each of the three selected point incidences.
  // Use their sum to couple the number of selected triples to the chart census.
  const incidence=[];
  for(const row of base.filter(l=>/^\s*pencil[0-2]:/.test(l))){
    for(const term of row.matchAll(/(\d+) (p\d+)/g))incidence.push([Number(term[1]),term[2]]);
  }
  add('size3exact',[...incidence,[-3,'x1']],'=',0);
  return [...base,...rows,'End'].join('\n');
}

function verifyBoundedFarkas(model, outcome) {
  const dual=new Map(outcome.Rows.map(row=>[row.Name,row.Dual]));
  const coefficients=new Map();
  const combination=[];
  let rhs=0n;
  for (const row of model.split('\n').slice(3,-1)) {
    const match=/^\s*(\w+): (.+) (<=|>=|=) (-?\d+)$/.exec(row);
    if(!match)return null;
    const [,name,expr,relation,right]=match;
    let y=BigInt(Math.round((dual.get(name)??0)*1e12));
    if(relation==='<='&&y<0n||relation==='>='&&y>0n)y=0n;
    if(!y)continue;
    combination.push([name,String(y)]);
    rhs+=BigInt(right)*y;
    const pieces=expr.match(/[+-]?\s*(?:\d+\s+)?[a-z]\d*/g);
    if(!pieces||pieces.join('').replace(/\s/g,'')!==expr.replace(/\s/g,''))return null;
    for(const piece of pieces){
      const [,sign,mag,x]=/^\s*([+-]?)\s*(?:(\d+)\s+)?([a-z]\d*)\s*$/.exec(piece);
      const c=(sign==='-'?-1n:1n)*BigInt(mag??'1')*y;
      coefficients.set(x,c+(coefficients.get(x)??0n));
    }
  }
  let minimum=0n;
  for(const [name,coefficient] of coefficients){
    if(coefficient>=0n||name==='s')continue;
    const upper={p:1210,u:121,v:18997,y:56}[name[0]]??{x0:17,x1:187,x2:5984,x3:8,x4:17,x5:93}[name];
    if(upper===undefined)return null;
    minimum+=coefficient*BigInt(upper);
  }
  return minimum>rhs?combination:null;
}


function possibleLineCounts(shape){
  const counts=Array(14).fill(0), collections=[];
  function complete(size,excess){
    if(size===9){
      if(excess!==0)return;
      const mass=counts.slice(5).reduce((s,c,i)=>s+c*(i+5),0);
      const n4=(442-2*counts[2]-3*counts[3]-mass)/4;
      if(!Number.isInteger(n4)||n4<0)return;
      counts[4]=n4;
      counts[0]=157-counts.slice(2).reduce((a,b)=>a+b,0);
      if(counts[0]<0)return;
      collections.push(counts.slice());
      return;
    }
    const penalty=size*(size-4);
    for(let n=0;n*penalty<=excess;n++){
      counts[size]=n;
      complete(size+1,excess-n*penalty);
    }
    counts[size]=0;
  }
  const most=4*shape.a2+3*shape.Z-204;
  if(most>=45)throw new Error('Input needs line traces above size eight');
  for(counts[2]=0;counts[2]<=shape.a2;counts[2]++){
    for(counts[3]=Math.ceil((204-4*counts[2])/3);counts[3]<=shape.Z;counts[3]++){
      complete(5,4*counts[2]+3*counts[3]-204);
    }
  }
  return collections;
}

async function main() {
  const input=JSON.parse(readFileSync(process.argv[2],'utf8'));
  const local=localProfiles(), highs=await loadHighs();
  const results=[];
  for(const shape of input){
    const branches=possibleLineCounts(shape);
    const tested=[];
    for(const counts of branches){
      const hard=withProjections(local,shape,counts);
      if(hard===null){tested.push({counts,missing:true,certified:true});continue;}
      const model=phaseOne(hard);
      const solution=highs.solve(model,{output_flag:false,time_limit:1});
      const r={counts,status:solution.Status,margin:solution.ObjectiveValue};
      if(solution.Status==='Optimal'&&solution.ObjectiveValue < -1e-7){
        r.certificate=verifyBoundedFarkas(model,solution);
        r.certified=!!r.certificate;
      }
      tested.push(r);
    }
    const open=tested.filter(x=>!x.certified);
    console.log(JSON.stringify({shape,branches:branches.length,left:open.length,
      open:open.map(({counts,margin,status})=>({counts,margin,status})).slice(0,6)}));
    results.push({shape,branches:tested,certified:open.length===0});
  }
  writeFileSync(process.argv[3],JSON.stringify(results));
}
main().catch(error=>{console.error(error);process.exitCode=1;});


