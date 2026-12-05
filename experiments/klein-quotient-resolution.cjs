'use strict';

const assert = require('node:assert/strict');
const { writeFileSync } = require('node:fs');
const { groupTable } = require('./group12-transversals.cjs');

const field = [0, 1, 2, 3];
const alpha = [0, 3, 1, 2];
const oldCells = field.flatMap(row => field.map(column => [
  row ^ alpha[column],
  row ^ alpha[column] ^ column,
]));
const zeroes = () => field.map(() => 0);

// Translating both of the remaining quotient coordinates through all four
// field elements makes the sum of these four profiles constant three.
function packet(firstStrips, secondStrips) {
  return field.map(shift => {
    const a = zeroes();
    const b = zeroes();
    firstStrips.forEach(index => a[index ^ shift]++);
    secondStrips.forEach(index => b[index ^ shift]++);
    return oldCells.map(([x, y]) => a[x] + b[y]);
  });
}

function construct() {
  const packets = [];
  for (let i = 0; i < 6; i++) {
    packets.push(packet([1, 2, 3], []), packet([], [1, 2, 3]));
  }
  for (const difference of [1, 2, 3]) {
    const opposite = field.find(x => x !== 0 && x !== difference);
    for (let i = 0; i < 3; i++) {
      packets.push(packet([0, difference], [0]));
      packets.push(packet([opposite], [0, difference]));
    }
  }
  assert.equal(packets.length, 30);
  return Array.from({ length: 10 }, (_, i) => packets.slice(3 * i, 3 * i + 3).flat());
}

function requiredPairs(name, quotient) {
  const table = groupTable(name);
  const vertices = table.flatMap((row, r) =>
    row.map((symbol, c) => ({ r, c, symbol, cell: 4 * quotient(r) + quotient(c) })));
  const counts = oldCells.map(() => oldCells.map(() => 0));
  for (const [i, a] of vertices.entries()) {
    for (const b of vertices.slice(i + 1)) {
      if (a.r === b.r || a.c === b.c || a.symbol === b.symbol) continue;
      const low = Math.min(a.cell, b.cell);
      const high = Math.max(a.cell, b.cell);
      counts[low][high]++;
    }
  }
  return counts;
}

function verify(rounds) {
  assert.equal(rounds.length, 10);
  const pairCounts = oldCells.map(() => oldCells.map(() => 0));
  for (const round of rounds) {
    assert.equal(round.length, 12);
    const incidenceCounts = oldCells.map(() => 0);
    for (const profile of round) {
      assert.equal(profile.reduce((a, b) => a + b, 0), 12);
      for (const dir of [i => i >> 2, i => i & 3, i => (i >> 2) ^ (i & 3)]) {
        for (const block of field) {
          assert.equal(profile.reduce((sum, count, i) =>
            sum + (dir(i) === block ? count : 0), 0), 3);
        }
      }
      for (const [i, count] of profile.entries()) {
        incidenceCounts[i] += count;
        for (let j = i; j < profile.length; j++) {
          pairCounts[i][j] += i === j ? count * (count - 1) / 2 : count * profile[j];
        }
      }
    }
    assert(incidenceCounts.every(count => count === 9));
  }
  const lines = rounds.flat();
  for (const [i, a] of lines.entries()) {
    for (const b of lines.slice(i + 1)) {
      assert(a.some((count, j) => count > 0 && b[j] > 0));
    }
  }
  assert.deepEqual(pairCounts, requiredPairs('abelian', a => Math.floor(a / 3)));
  assert.deepEqual(pairCounts, requiredPairs('dihedral', a => 2 * Math.floor(a / 6) + a % 2));
  return pairCounts.flat().reduce((sum, count) => sum + count, 0);
}

const rounds = construct();
const pairs = verify(rounds);
if (process.argv[2]) {
  writeFileSync(process.argv[2], JSON.stringify({ rounds }, null, 2) + '\n');
}
console.log({ verified: true, rounds: rounds.length, profiles: rounds.flat().length, pairs });
