'use strict';

const assert = require('node:assert/strict');
const { groupTable, transversals } = require('./group12-transversals.cjs');

const field = [0, 1, 2, 3];
const alpha = [0, 3, 1, 2];
const oldCoords = field.flatMap(row => field.map(column => ({
  row,
  column,
  symbol: row ^ column,
  a: row ^ alpha[column],
  b: row ^ alpha[column] ^ column,
})));
const profileKey = counts => counts.join('');

function sumCoefficients(pieces, fieldValue, offset) {
  return pieces.filter(piece => piece === fieldValue + offset).length;
}

function componentProfiles() {
  const results = new Map();
  for (let i = 0; i < 8; i++) {
    for (let j = i; j < 8; j++) {
      for (let k = j; k < 8; k++) {
        const pieces = [i, j, k];
        const counts = oldCoords.map(({ a, b }) =>
          sumCoefficients(pieces, a, 0) + sumCoefficients(pieces, b, 4));
        const profile = profileKey(counts);
        assert(!results.has(profile));
        results.set(profile, { pieces, counts });
      }
    }
  }
  return results;
}

function balancedProfiles() {
  const rows = field.flatMap(a => field.flatMap(b => field.flatMap(c => {
    const d = 3 - a - b - c;
    return d < 0 ? [] : [[a, b, c, d]];
  })));
  const profiles = [];
  for (const first of rows) {
    for (const second of rows) {
      for (const third of rows) {
        const fourth = field.map(i => 3 - first[i] - second[i] - third[i]);
        if (fourth.some(n => n < 0)) continue;
        const counts = [...first, ...second, ...third, ...fourth];
        if (field.every(s => oldCoords.reduce((sum, point, i) =>
          sum + (point.symbol === s ? counts[i] : 0), 0) === 3)) {
          profiles.push(profileKey(counts));
        }
      }
    }
  }
  return profiles;
}

const quotient = {
  abelian: a => Math.floor(a / 3),
  dihedral: a => 2 * Math.floor(a / 6) + a % 2,
};
const profiles = componentProfiles();
const balanced = balancedProfiles();
assert.equal(profiles.size, 120);
assert.equal(balanced.length, profiles.size);
assert(balanced.every(key => profiles.has(key)));

const throughOrigin = [...profiles].filter(([, { counts }]) => counts[0] > 0);
const possible = { universal: balanced.length, throughOrigin: throughOrigin.length };
for (const [name, q] of Object.entries(quotient)) {
  const table = groupTable(name);
  for (const [a, row] of table.entries()) {
    row.forEach((symbol, b) => assert.equal(q(symbol), q(a) ^ q(b)));
  }
  const { result } = transversals(table);
  const census = new Map();
  const split = Array(4).fill(0);
  for (const line of result) {
    const counts = Array(16).fill(0);
    line.forEach((col, row) => counts[4 * q(row) + q(col)]++);
    const key = profileKey(counts);
    assert(profiles.has(key) && counts[0] > 0);
    census.set(key, (census.get(key) || 0) + 1);
    const { pieces } = profiles.get(key);
    split[pieces.filter(p => p < 4).length]++;
  }
  const missing = throughOrigin.filter(([key]) => !census.has(key))
    .map(([key, { pieces }]) => ({ key, pieces }));
  possible[name] = {
    transversals: result.length,
    profilesRealized: census.size,
    minMultiplicity: Math.min(...census.values()),
    maxMultiplicity: Math.max(...census.values()),
    transversalCountsByFirstDirectionMultiplicity: split,
    missing,
  };
}
console.log(JSON.stringify(possible, null, 2));
