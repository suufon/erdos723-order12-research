'use strict';

const assert = require('node:assert/strict');
const {pairCover} = require('./affine-pair-cover.cjs');

const q = 5;
const labels = Array.from({length: q}, (_, i) => i);
const rows = labels.map(x => labels.map(y => q * x + y));
const columns = labels.map(y => labels.map(x => q * x + y));

function* permutations(free, prefix = []) {
  if (!free.length) {
    yield prefix.map((y, x) => q * x + y);
    return;
  }
  for (const y of free) yield* permutations(free.filter(k => k !== y), [...prefix, y]);
}

const transversals = [...permutations(labels)];
const throughOrigin = transversals.filter(line => line[0] === 0);
const intersections = (a, b) => a.filter(point => b.includes(point)).length;
const add = (classes, {line, direction}) =>
  classes.map((group, d) => d === direction ? [...group, line] : group);
const signature = classes => classes.flat().map(line => line.slice().sort((a, b) => a - b).join(',')).sort();
const counts = {pencils: 0, inputs: 0, completed: 0, excluded: 0, oneRankGap: 0};

function compare(classes, pencil) {
  const baseline = pairCover(q, classes, {pencil});
  const checked = pairCover(q, classes, {pencil, prime: q});
  assert(['completed', 'excluded-by-completion'].includes(baseline.status));
  assert.equal(checked.status === 'completed', baseline.status === 'completed');
  if (baseline.completed) {
    assert.deepEqual(signature(checked.completed), signature(baseline.completed));
    counts.completed++;
  } else {
    assert(checked.status.startsWith('excluded-'));
    counts.excluded++;
  }
  counts.inputs++;
  if (checked.codeExtensions === 2) counts.oneRankGap++;
}

function checkPencil(rays) {
  const classes = [rows, columns, ...rays.map(ray => [ray])];
  const pencil = [rows[0], columns[0], ...rays];
  const candidates = transversals.filter(line => line[0] !== 0 &&
    rays.every(ray => intersections(ray, line) <= 1)).map(line => ({
    line,
    direction: 2 + rays.findIndex(ray => intersections(ray, line) === 0),
  }));
  counts.pencils++;
  compare(classes, pencil);
  for (const [i, a] of candidates.entries()) {
    const partial = add(classes, a);
    compare(partial, pencil);
    for (const b of candidates.slice(i + 1)) {
      if (intersections(a.line, b.line) === Number(a.direction !== b.direction)) {
        compare(add(partial, b), pencil);
      }
    }
  }
}

function chooseRays(rays, start) {
  if (rays.length === q - 1) return checkPencil(rays);
  for (let i = start; i < throughOrigin.length; i++) {
    const line = throughOrigin[i];
    if (rays.every(ray => intersections(ray, line) === 1)) chooseRays([...rays, line], i + 1);
  }
}

chooseRays([], 0);
assert.deepEqual(counts, {pencils: 24, inputs: 6840, completed: 4914, excluded: 1926, oneRankGap: 1728});
console.log(JSON.stringify(counts));
