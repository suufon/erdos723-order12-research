
'use strict';

const assert = require('node:assert/strict');
const {groupTable, transversals} = require('./group12-transversals.cjs');
const {cutForAnchor, normalizeLine} = require('./group-pencil-cuts.cjs');

const n = 12;
const keys = Array.from({length:n}, (_,p) => p);
const legal = table => keys.slice(1).flatMap(r => keys.slice(1).filter(c => table[r][c])
  .map(c => n * r + c));
const weight = v => v ? 1 + weight(v & (v - 1)) : 0;

function run(group, maxPencils, timeLimit) {
  const table = groupTable(group);
  const normalized = transversals(table).result;
  const lineColumns = new Map(legal(table).map((p,i) => [p, i+1]));
  const firstData = 1 + lineColumns.size;
  const length = firstData + normalized.length * (n-1);
  const L = new Int32Array(length);
  const R = new Int32Array(length);
  const U = new Int32Array(length);
  const D = new Int32Array(length);
  const top = new Int32Array(length);
  const rowId = new Int32Array(length);
  const count = new Int32Array(firstData);
  for (let i = 0; i < firstData; i++) {
    U[i] = D[i] = i;
    L[i] = i ? i - 1 : firstData - 1;
    R[i] = i === firstData - 1 ? 0 : i + 1;
  }
  let next = firstData;
  const orbit = [];
  const start = Date.now();
  for (const [id,line] of normalized.entries()) {
    const first = next;
    for (let r = 1; r < n; r++) {
      const node = next++;
      const col = lineColumns.get(r*n+line[r]);
      assert(col > 0);
      top[node] = col;
      rowId[node] = id;
      U[node] = U[col];
      D[U[col]] = node;
      D[node] = col;
      U[col] = node;
      count[col]++;
      L[node] = r === 1 ? first + n - 2 : node - 1;
      R[node] = r === n-1 ? first : node + 1;
    }
    orbit[id] = normalizeLine(table,line,0);
  }
  assert.equal(next,length);

  function cover(c) {
    R[L[c]] = R[c];
    L[R[c]] = L[c];
    for (let i=D[c];i!==c;i=D[i]) for (let j=R[i];j!==i;j=R[j]) {
      D[U[j]] = D[j];
      U[D[j]] = U[j];
      count[top[j]]--;
    }
  }
  function uncover(c) {
    for (let i=U[c];i!==c;i=U[i]) for (let j=L[i];j!==i;j=L[j]) {
      count[top[j]]++;
      D[U[j]] = U[D[j]] = j;
    }
    R[L[c]] = L[R[c]] = c;
  }

  let nodes = 0;
  let checked = 0;
  let pruned = 0;
  let out;
  let firstPencil;
  let firstCut;
  const cuts = normalized.map(() => []);
  const inPencil = new Uint8Array(normalized.length);
  const stack = [];
  const candidate = keys.map(b => b ? normalized.map(line => normalizeLine(table,line,b)) : []);
  const sizes = {};
  function checkComplete() {
    checked++;
    firstPencil ??= stack.map(id => normalized[id].map(c => c.toString(12)).join(''));
    const rays = stack.map(id => orbit[id]);
    for (const b of keys.slice(1)) {
      const obstructions = cutForAnchor(b,candidate[b],rays);
      if (!obstructions.length) continue;
      for (const obstruction of obstructions.slice(0, 4)) {
        const ids = stack.filter((_, i) => obstruction.mask & (1 << i));
        const size = ids.length;
        assert.equal(size,weight(obstruction.mask));
        for (const id of ids) cuts[id].push(ids);
        sizes[size] = (sizes[size] || 0) + 1;
        firstCut ??= obstruction;
      }
      return;
    }
    out = {status:'passes all row-axis point coverage',pencil:stack.slice()};
  }

  function search() {
    nodes++;
    if (nodes % 2048 === 0 && Date.now()-start > timeLimit) out = {status:'time limit'};
    if (out) return;
    if (R[0] === 0) {
      assert.equal(stack.length,n-2);
      checkComplete();
      if (!out && checked >= maxPencils) out = {status:'pencil limit'};
      return;
    }
    let c = R[0];
    for (let i=R[c];i;i=R[i]) if (count[i] < count[c]) c = i;
    if (count[c] === 0) return;
    cover(c);
    for (let r=D[c];r!==c;r=D[r]) {
      const id = rowId[r];
      inPencil[id] = 1;
      if (cuts[id].some(ids => ids.every(x => inPencil[x]))) pruned++;
      else {
        stack.push(id);
        for (let j=R[r];j!==r;j=R[j]) cover(top[j]);
        search();
        for (let j=L[r];j!==r;j=L[j]) uncover(top[j]);
        stack.pop();
      }
      inPencil[id] = 0;
      if (out) break;
    }
    uncover(c);
  }
  search();
  return {group,...(out || {status:'exhausted'}),nodes,checked,pruned,sizes,firstPencil,firstCut,
    ms:Date.now()-start};
}
const [group,count,timeout] = process.argv.slice(2);
console.log(JSON.stringify(run(group,Number(count),Number(timeout))));

