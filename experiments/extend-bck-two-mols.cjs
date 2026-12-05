'use strict';

const assert = require('node:assert/strict');

// Bose, Chakravarti, and Knuth, 1960, Table 2.
const identity = '00 01 02 03 04 05 10 11 12 13 14 15';
const source = [
  [
    identity,
    '00 02 01 14 13 15 03 05 04 11 10 12',
    '00 14 04 12 02 10 13 01 11 05 15 03',
    '00 05 13 02 14 11 12 04 15 01 03 10',
    '00 10 05 11 15 04 02 12 14 03 01 13',
  ],
  [
    identity,
    '00 02 01 11 10 12 13 15 14 04 03 05',
    '00 11 04 15 02 13 03 14 01 12 05 10',
    '00 12 03 02 14 11 05 04 15 01 10 13',
    '00 13 15 01 05 14 12 02 11 10 04 03',
  ],
];
const n = 12;
const indices = Array.from({length: n}, (_, i) => i);
const add = (a, b) => ((Math.floor(a / 6) + Math.floor(b / 6)) % 2) * 6 + (a + b) % 6;


function allExtensions(raw, omitted) {
  const rows = raw.filter((_, i) => !omitted.includes(i));
  const masks = rows.map(line => line.split(' ').map(([a, b]) => 6 * Number(a) + Number(b)));
  const symbols = masks.map(map => indices.map(r => indices.map(c => 1 << add(map[r], c))));
  const normalized = [];
  const chosen = [];
  let rowNodes = 0;
  function searchRows(r, used) {
    rowNodes++;
    if (r === n) {
      normalized.push(chosen.slice());
      return;
    }
    const candidates = r ? indices : [0];
    for (const c of candidates) {
      const value = [1 << c, ...symbols.map(square => square[r][c])];
      if (value.some((bit, i) => (bit & used[i]) !== 0)) continue;
      chosen.push(c);
      searchRows(r + 1, used.map((state, i) => state | value[i]));
      chosen.pop();
    }
  }
  searchRows(0, Array(rows.length + 1).fill(0));

  const lines = normalized.flatMap(line => indices.map(translation =>
    line.map((c, r) => n * r + add(c, translation))));
  assert.equal(new Set(lines.map(line => line.join(','))).size, lines.length);
  const count = n ** 2;
  const byPoint = Array.from({length: count}, () => []);
  const bits = Array.from({length: count}, (_, p) => 1n << BigInt(p));
  const all = (1n << BigInt(count)) - 1n;
  const lineBits = lines.map((line, index) => {
    for (const p of line) byPoint[p].push(index);
    return line.reduce((union, p) => union | bits[p], 0n);
  });

  let coverNodes = 0;
  const candidates = [];
  function exactCover(remaining, used) {
    coverNodes++;
    if (!remaining) {
      candidates.push(used.slice());
      return;
    }
    let smallest = null;
    for (const [p, bit] of bits.entries()) {
      if (!(remaining & bit)) continue;
      const lines = byPoint[p].filter(id => (lineBits[id] & remaining) === lineBits[id]);
      if (!lines.length) return;
      if (!smallest || lines.length < smallest.length) smallest = lines;
    }
    for (const line of smallest) {
      used.push(line);
      exactCover(remaining ^ lineBits[line], used);
      used.pop();
    }
  }
  exactCover(all, []);

  function compatible(a, b) {
    const labels = Array(count);
    b.forEach((line, i) => lines[line].forEach(p => {labels[p] = i;}));
    return a.every(line => new Set(lines[line].map(p => labels[p])).size === n);
  }
  const edges = candidates.map((a, i) => candidates.map((b, j) => j > i && compatible(a, b)));
  let maxAdditional = 0;
  function clique(head, more) {
    maxAdditional = Math.max(maxAdditional, head);
    if (head + more.length <= maxAdditional) return;
    for (const [i, v] of more.entries()) {
      clique(head + 1, more.slice(i + 1).filter(w => edges[v][w]));
    }
  }
  clique(0, [...candidates.keys()]);
  return {omitted, rowNodes, normalizedTransversals: normalized.length, coverNodes,
    distinctOrthogonalMates: candidates.length, maxAdditional,
    orthogonalPairs: edges.reduce((sum, row) => sum + row.filter(Boolean).length, 0)};
}

for (const [i, maps] of source.entries()) {
  for (const a of maps.keys()) for (const b of maps.keys()) if (a < b) console.log(JSON.stringify({source: i + 1, kept: [a,b], ...allExtensions(maps, [...maps.keys()].filter(k => k !== a && k !== b))}));
}



