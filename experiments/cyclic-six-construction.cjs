'use strict';

const assert = require('node:assert/strict');
const { writeFileSync } = require('node:fs');

const ternary = [0, 1, 2];
const binary = [0, 1, 2, 3];
const mod3 = n => (n + 3) % 3;
const parityRow = p => p >> 1;
const parityColumn = p => p & 1;

// In CRT coordinates t = column mod 3 and layer = (row - column) mod 3.
function cell(layer, t, parity) {
  const row = mod3(layer + t);
  const column = t;
  const rowMod6 = row + 3 * ((row ^ parityRow(parity)) & 1);
  const colMod6 = column + 3 * ((column ^ parityColumn(parity)) & 1);
  return 6 * rowMod6 + colMod6;
}

function parityMap(p) {
  return (parityColumn(p) << 1) | (parityRow(p) ^ parityColumn(p));
}

function constructResolution() {
  const withinLayers = binary.map(offset =>
    ternary.flatMap(layer => binary.map(p => {
      const q = parityMap(p) ^ offset;
      return [cell(layer, 0, p), cell(layer, 1, q), cell(layer, 2, p ^ q)];
    })),
  );

  // The allowable shifts (delta t, delta parity) between consecutive layers.
  // These two triples partition the six shifts and each has sum zero.
  const shiftTriples = [
    [[0, 3], [1, 1], [2, 2]],
    [[0, 1], [1, 2], [2, 3]],
  ];
  const betweenLayers = shiftTriples.flatMap(shifts =>
    ternary.map(start => {
      const [dt, dp] = shifts[start];
      const [et, ep] = shifts[mod3(start + 1)];
      return ternary.flatMap(t => binary.map(p => [
        cell(0, t, p),
        cell(1, mod3(t + dt), p ^ dp),
        cell(2, mod3(t + dt + et), p ^ dp ^ ep),
      ]));
    }),
  );
  return [...withinLayers, ...betweenLayers];
}

function verifyResolution(rounds) {
  const size = 36;
  const order = 6;
  const eligible = (a, b) => {
    const rowA = Math.floor(a / order);
    const rowB = Math.floor(b / order);
    const colA = a % order;
    const colB = b % order;
    return rowA !== rowB && colA !== colB &&
      (rowA + colA) % order !== (rowB + colB) % order;
  };
  const pairKey = (a, b) => Math.min(a, b) * size + Math.max(a, b);

  assert.equal(rounds.length, 10);
  const pairs = new Set();
  for (const round of rounds) {
    assert.equal(round.length, 12);
    const points = new Set(round.flat());
    assert.equal(points.size, size);
    for (let point = 0; point < size; point++) assert(points.has(point));
    for (const triple of round) {
      assert.equal(triple.length, 3);
      const [a, b, c] = triple;
      for (const [u, v] of [[a, b], [a, c], [b, c]]) {
        assert(eligible(u, v));
        const key = pairKey(u, v);
        assert(!pairs.has(key));
        pairs.add(key);
      }
    }
  }
  for (let a = 0; a < size; a++) {
    for (let b = a + 1; b < size; b++) {
      assert.equal(pairs.has(pairKey(a, b)), eligible(a, b));
    }
  }
  return pairs.size;
}

const rounds = constructResolution();
const pairs = verifyResolution(rounds);
if (process.argv[2]) {
  writeFileSync(process.argv[2], JSON.stringify({ order: 6, rounds }, null, 2) + '\n');
}
console.log({ verified: true, rounds: rounds.length, triples: rounds.flat().length, pairs });
