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

function buildSquares(raw) {
  const maps = raw.map(line => line.split(' ').map(([a, b]) => 6 * Number(a) + Number(b)));
  maps.forEach(map => assert.equal(new Set(map).size, n));
  return maps.map(map => indices.flatMap(r => indices.map(c => add(map[r], c))));
}

function examine(raw, index) {
  const squares = buildSquares(raw);
  for (const square of squares) for (const i of indices) {
    assert.equal(new Set(indices.map(k => square[n * i + k])).size, n);
    assert.equal(new Set(indices.map(k => square[n * k + i])).size, n);
  }
  for (const [i, a] of squares.entries()) for (const b of squares.slice(i + 1)) {
    assert.equal(new Set(a.map((x, p) => n * x + b[p])).size, n * n);
  }

  const labels = indices.map(r => indices.map(c => [
    1 << c, ...squares.map(square => 1 << square[n * r + c]),
  ]));
  const transversals = [];
  let nodes = 0;
  function enumerate(r, used, chosen) {
    nodes++;
    if (r === n) {
      transversals.push(chosen.slice());
      return;
    }
    // Translating every column by the same group element translates every
    // symbol in every square, so every orbit has a transversal through (0,0).
    const candidates = r === 0 ? [0] : indices;
    for (const c of candidates) {
      const masks = labels[r][c];
      if (!masks.every((mask, i) => (mask & used[i]) === 0)) continue;
      chosen.push(c);
      enumerate(r + 1, masks.map((mask, i) => used[i] | mask), chosen);
      chosen.pop();
    }
  }
  enumerate(0, Array(6).fill(0), []);

  function findCore() {
    const assigned = [0, ...indices.slice(1)];
    let best = assigned;
    let bestNodes = nodes;
    function tryRows(rows) {
      let checked = 0;
      function visit(i, choices) {
        checked++;
        if (i === rows.length) return true;
        const candidates = i === 0 ? [0] : indices;
        return candidates.some(c => {
          const r = rows[i];
          return choices.every(([s, b]) => c !== b &&
            squares.every(square => square[n * r + c] !== square[n * s + b]))
            && visit(i + 1, [...choices, [r, c]]);
        });
      }
      if (!visit(0, [])) {
        best = rows;
        bestNodes = checked;
      }
    }
    for (let mask = 1; mask < 1 << n; mask += 2) {
      const rows = assigned.filter(r => (mask & (1 << r)) !== 0);
      if (rows.length < best.length) tryRows(rows);
    }
    return {rows: best, nodes: bestNodes};
  }

  console.log(JSON.stringify({set: index + 1, normalizedTransversals: transversals.length, nodes,
    firstTransversal: transversals[0], core: transversals.length ? null : findCore()}));
}

if (require.main === module) source.forEach(examine);

module.exports = {bckSquares: () => source.map(buildSquares)};
