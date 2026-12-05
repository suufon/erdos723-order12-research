'use strict';

const assert = require('node:assert/strict');
const n = 12;
const range = count => Array.from({length: count}, (_, i) => i);
const mod = (a, m) => (a % m + m) % m;
const rotation = [[0,1,2,3], [0,2,3,1], [0,3,1,2]];

const operations = {
  c12: (a, b) => (a + b) % n,
  abelian: (a, b) => 3 * (Math.floor(a / 3) ^ Math.floor(b / 3)) + (a + b) % 3,
  dihedral: (a, b) =>
    6 * (Math.floor(a / 6) ^ Math.floor(b / 6)) + mod(a % 6 + (a < 6 ? 1 : -1) * (b % 6), 6),
  alternating: (a, b) => 3 * (Math.floor(a / 3) ^ rotation[a % 3][Math.floor(b / 3)]) + (a + b) % 3,
  dicyclic: (a, b) => 3 * ((Math.floor(a / 3) + Math.floor(b / 3)) % 4) +
    mod(a % 3 + (Math.floor(a / 3) % 2 ? -1 : 1) * (b % 3), 3),
};

function groupTable(name) {
  const op = operations[name];
  assert(op, 'Unknown group');
  const numbers = range(n);
  const table = numbers.map(a => numbers.map(b => op(a, b)));
  for (const a of numbers) {
    assert.equal(table[a][0], a);
    assert.equal(table[0][a], a);
    assert.equal(new Set(table[a]).size, n);
    assert.equal(new Set(numbers.map(b => table[b][a])).size, n);
    for (const b of numbers) for (const c of numbers) {
      assert.equal(table[table[a][b]][c], table[a][table[b][c]]);
    }
  }
  return table;
}

function transversals(table) {
  const result = [];
  let nodes = 0;
  const choices = [0];
  function search(r, cols, symbols) {
    nodes++;
    if (r === n) {
      result.push(choices.slice());
      return;
    }
    for (let c = 1; c < n; c++) {
      const s = table[r][c];
      if (cols & (1 << c) || symbols & (1 << s)) continue;
      choices.push(c);
      search(r + 1, cols | (1 << c), symbols | (1 << s));
      choices.pop();
    }
  }
  search(1, 1, 1);
  return {result, nodes};
}

function census(name) {
  const table = groupTable(name);
  const numbers = range(n).slice(1);
  const support = numbers.map(r => range(n).map(() => 0));
  const {result, nodes} = transversals(table);
  for (const line of result) for (const r of numbers) support[r - 1][line[r]]++;
  const counts = numbers.flatMap(r => numbers.filter(c => table[r][c] !== 0)
    .map(c => support[r - 1][c]));
  const orbitTypes = new Map();
  for (const count of counts) orbitTypes.set(count, (orbitTypes.get(count) || 0) + 1);
  return {name, normalizedTransversals: result.length, nodes,
    involutions: numbers.filter(r => table[r][r] === 0).length,
    pairs: counts.length, support: [...orbitTypes].sort((a,b) => a[0]-b[0])};
}

if (require.main === module) {
  for (const name of Object.keys(operations)) console.log(JSON.stringify(census(name)));
}
module.exports = {groupTable, transversals};

