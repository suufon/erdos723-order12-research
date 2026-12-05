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


const {checkAffineClasses} = require('./triangle-sat.cjs');
const {completeWithAnchor} = require('./complete-anchored-net.cjs');
const bits = Array.from({length: n ** 2}, (_, p) => 1n << BigInt(p));
const points = [...bits.keys()];
const maskOf = items => items.reduce((mask, p) => mask | bits[p], 0n);
const rows = indices.map(r => indices.map(c => n * r + c));
const cols = indices.map(c => indices.map(r => n * r + c));

function anchorsForPair(raw, kept) {
  const factor = kept.map(i => raw[i].split(' ').map(([a, b]) => 6 * Number(a) + Number(b)));
  const squares = factor.map(map => indices.flatMap(r => indices.map(c => add(map[r], c))));
  const old = [rows, cols, ...squares.map(values => indices.map(k =>
    points.filter(p => values[p] === k)))];
  const used = checkAffineClasses(n, old);

  const normalized = [];
  const chosen = [];
  function search(r, existing) {
    if (r === n) {
      normalized.push(chosen.slice());
      return;
    }
    for (const c of r ? indices : [0]) {
      const p = n * r + c;
      const labels = [c, squares[0][p], squares[1][p]];
      if (!labels.every((k, i) => !(existing[i] & (1 << k)))) continue;
      chosen.push(c);
      search(r + 1, existing.map((mask, i) => mask | (1 << labels[i])));
      chosen.pop();
    }
  }
  search(0, [0, 0, 0]);

  let firstCover;
  const unsupported = [];
  const counts = indices.map(r => {
    const a = n * r;
    const residual = points.filter(p => p !== a && !used[a].has(p));
    assert.equal(residual.length, 99);
    const candidates = normalized.map(cols => {
      const atA = cols[r];
      const inverse = (atA >= 6 ? 6 : 0) + ((6 - (atA % 6)) % 6);
      const line = cols.map((c, j) => n * j + add(c, inverse));
      assert(line.includes(a));
      return {line, mask: maskOf(line) ^ bits[a]};
    });
    const byPoint = new Map(residual.map(p => [p, candidates.filter(L => L.mask & bits[p])]));
    unsupported.push(residual.filter(p => byPoint.get(p).length === 0).length);
    let solutions = 0;
    function exactCover(remaining, selected) {
      if (!remaining) {
        assert.equal(selected.length, 9);
        solutions++;
        firstCover ??= {a, lines: selected.slice()};
        return;
      }
      let smallest;
      for (const p of residual) {
        if (!(remaining & bits[p])) continue;
        const available = byPoint.get(p).filter(L => (L.mask & remaining) === L.mask);
        if (!available.length) return;
        if (!smallest || available.length < smallest.length) smallest = available;
      }
      for (const L of smallest) {
        selected.push(L.line);
        exactCover(remaining ^ L.mask, selected);
        selected.pop();
      }
    }
    exactCover(maskOf(residual), []);
    return solutions;
  });

  let anchorResult;
  if (firstCover) {
    const extended = completeWithAnchor(n, old, firstCover.lines[0]);
    anchorResult = {status: extended.status, stage: extended.stage,
      bundleCounts: extended.stats.local.map(t => t.bundles)};
  }
  return {kept, normalizedTransversals: normalized.length,
    fullPencilsByRow: counts, unsupported: [Math.min(...unsupported), Math.max(...unsupported)], sample: firstCover, anchorResult};
}
for (const [i, maps] of source.entries()) {
  for (const a of maps.keys()) for (const b of maps.keys()) if (a < b) {
    console.log(JSON.stringify({family: i + 1, ...anchorsForPair(maps, [a,b])}));
  }
}


