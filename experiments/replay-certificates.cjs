// Necessary line packing conditions on PG(4, 3) for 34 nonzero labels.
'use strict';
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
    function pack(index, used, incidence) {
      if (index === triples.length) {
        const anchorPairs=colorCounts.map((count,type)=>count*choose2(points.length-[0,1,2,2][type]));
        const signature = [...pairCounts, collinearTriples, triples.length, ...incidence, ...anchorPairs];
        profiles.set(signature.join(','), signature);
        return;
      }
      const {incidence: next, pairMask} = triples[index];
      pack(index + 1, used, incidence);
      if ((used & pairMask) === 0n) {
        pack(index + 1, used | pairMask, incidence.map((x, i) => x + next[i]));
      }
    }
    pack(0, 0n, [0, 0, 0]);
  }
  visit();
  return [...profiles.values()];
}

function buildModel(profiles, shape, anchorOptions) {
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

  if (anchorOptions) {
    const block = [];
    const anchored = [];
    const minimumPairs = [same+opposite, same+opposite+6,
      same+opposite+11, same+opposite+7];
    for (let color=0;color<classes.length;color++) {
      if (!classes[color]) continue;
      const permitted = anchorOptions[[0,1,2,2][color]].filter(r=>
        r.pairs>=minimumPairs[color] && r.counts.every((value,i)=>value<=shape.W[i]));
      if(!permitted.length)return null;
      const members = permitted.map(option=>{
        const variable='a'+anchored.length;
        const member={color,variable,...option};
        anchored.push(member);
        return member;
      });
      lines.push(' color'+color+': '+members.map(m=>m.variable).join(' + ')+' = '+classes[color]);
      const left = members.filter(m=>m.pairs).map(m=>m.pairs+' '+m.variable);
      const right = columns.flatMap((signature,index)=>signature[15+color]?[signature[15+color]+' p'+index]:[]);
      if(left.length||right.length)lines.push(' collisions'+color+': '
        +(left.length?left.join(' + ')+(right.length?' - ':''):'- ')
        +right.join(' - ')+' = 0');
    }
    for (let i=0;i<shape.W.length;i++){
      if(!shape.W[i])continue;
      const unweighted=anchored.filter(m=>m.counts[i]).map(m=>m.counts[i]+' '+m.variable);
      const weighted=anchored.flatMap(m=>{
        const weight=[0,1,2,2][m.color]*m.counts[i];
        return weight?[weight+' '+m.variable]:[];
      });
      if(!unweighted.length || !weighted.length)return null;
      lines.push(' occupancy'+i+': '+unweighted.join(' + ')+' = '+40*shape.W[i]);
      lines.push(' mass'+i+': '+weighted.join(' + ')+' = '+(16-3*i)*shape.W[i]);
    }
  }
  const int = process.argv.includes('--integer');

  if (int) lines.push('Generals', ...columns.map((_, i) => 'p' + i));
  lines.push('End');
  return lines.join('\n');
}



function possibleAnchorSpectra(multiplicity, local32) {
  const support=34-multiplicity;
  const maxBin=7-multiplicity;
  const maxPairs=Math.floor(support/maxBin)*choose2(maxBin)+choose2(support%maxBin);
  const indexSum=27*support/3-240;
  const spectrum=[];
  const out=[];
  function visit(k,left,remaining) {
    if(k===1){
      if(remaining<0||remaining>left)return;
      const counts=[left-remaining,remaining,...[...spectrum].reverse()];
      const pairs=(counts.reduce(
        (sum,count,idx)=>sum+count*choose2(18+3*idx),0
      )-18*choose2(support))/9;
      if(!Number.isInteger(pairs)||pairs<0||pairs>maxPairs)return;
      if(12*choose3(support)+6*(support-2)*pairs < counts.reduce(
        (sum,count,idx)=>sum+count*choose3(18+3*idx),0
      ))return;
      if(multiplicity===2&&!local32.has(counts.join(',')))return;
      out.push({counts,pairs});
      return;
    }
    for(let n=0;n<=left&&n*k<=remaining;n++){
      spectrum.push(n);
      visit(k-1,left-n,remaining-n*k);
      spectrum.pop();
    }
  }
  visit(5,40,indexSum);
  return out;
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


function check(model, certificate, softened) {
  const multipliers=new Map(certificate);
  if(multipliers.size!==certificate.length)return false;
  const coefficients=new Map();
  let rhs=0n;
  for(const line of model.split('\n').slice(3,-1)){
    const [,name,expression,relation,right]=/^\s*(\w+): (.+) (<=|>=|=) (-?\d+)$/.exec(line);
    if(!multipliers.has(name))continue;
    const multiplier=BigInt(multipliers.get(name));
    multipliers.delete(name);
    if(relation==='<='&&multiplier<0n||relation==='>='&&multiplier>0n)return false;
    const pieces=expression.trim().match(/[+-]?\s*(?:[0-9]+\s+)?[a-z][0-9]*/g)??[];
    if(pieces.join('').replace(/\s/g,'')!==expression.replace(/\s/g,''))return false;
    for(const token of pieces){
      const [,sign,count,variable]=/^\s*([+-]?)\s*(?:(\d+)\s+)?([a-z]\d*)\s*$/.exec(token);
      const coefficient=BigInt(count??'1')*(sign==='-'?-1n:1n);
      coefficients.set(variable,(coefficients.get(variable)??0n)+coefficient*multiplier);
    }
    rhs+=BigInt(right)*multiplier;
  }
  if(multipliers.size)return false;
  const special=softened?'s':'t';
  const bound=softened?0n:coefficients.get(special)??0n;
  coefficients.delete(special);
  return (softened||bound>0n) && rhs<bound && [...coefficients.values()].every(value=>value>=0n);
}

function branchReplays(hard, proof, guards=[]) {
  if(proof.certificate){
    const model=hard.slice(0,-3)+guards.join('\n')+(guards.length?'\n':'')+'End';
    return check(phaseOne(model),proof.certificate,true);
  }
  const {name,split,prior,next}=proof;
  if(!/^p\d+$/.test(name)||!Number.isSafeInteger(split)||!prior||!next)return false;
  if(!new RegExp('\\b'+name+'\\b').test(hard))return false;
  const row=' branch'+guards.length+': '+name;
  return branchReplays(hard,prior,[...guards,row+' <= '+split])
    && branchReplays(hard,next,[...guards,row+' >= '+(split+1)]);
}

const read = arg => JSON.parse(readFileSync(arg,'utf8'));
const profiles=localProfiles();
const local32=new Set(read(process.argv[5]));
const options=[0,1,2].map(m=>possibleAnchorSpectra(m,local32));
let first=0, second=0, third=0;
for(const entry of read(process.argv[2]).filter(r=>r.certified)){
  if(!check(buildModel(profiles,entry.shape),entry.certificate,false))
    throw new Error('Line certificate failed: '+JSON.stringify(entry.shape));
  first++;
}
for(const entry of read(process.argv[3]).filter(r=>r.certified)){
  const hard=buildModel(profiles,entry.shape,options);
  if(entry.status==='Missing spectrum' ? hard!==null : !hard||!check(phaseOne(hard),entry.certificate,true))
    throw new Error('Anchor certificate failed: '+JSON.stringify(entry.shape));
  second++;
}
for(const entry of read(process.argv[4]).filter(r=>r.proof)){
  if(!branchReplays(buildModel(profiles,entry.shape),entry.proof))
    throw new Error('Branch certificate failed: '+JSON.stringify(entry.shape));
  third++;
}
console.log({lineCertificates:first,anchorCertificates:second,branchCertificates:third});

