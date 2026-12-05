'use strict';

const assert = require('node:assert/strict');
const {checkAffineClasses, fieldTriangle, triangleNet, verifyDimacsAssignment} =
  require('./triangle-sat.cjs');

const range = n => Array.from({length: n}, (_, i) => i);

function completeLastClass(q, classes) {
  assert.equal(classes.length, q);
  const covered = checkAffineClasses(q, classes);
  const points = [...covered.keys()];
  const unused = new Set(points);
  const missing = [];
  while (unused.size) {
    const seed = unused.values().next().value;
    const line = points.filter(p => !covered[seed].has(p));
    assert.equal(line.length, q);
    for (const point of line) {
      assert(unused.delete(point));
      assert(line.every(other => !covered[point].has(other)));
    }
    missing.push(line);
  }
  const completed = [...classes, missing];
  assert(checkAffineClasses(q, completed).every(p => p.size === q ** 2 - 1));
  return completed;
}

function completeDeficiencyThree(q, classes, base) {
  assert.equal(classes.length, q - 2);
  assert.equal(new Set(base).size, q);
  const covered = checkAffineClasses(q, classes);
  const pointCount = covered.length;
  for (const a of base) {
    assert(a >= 0 && a < pointCount);
    assert(base.every(b => !covered[a].has(b)));
  }

  const outside = range(pointCount).filter(p => !base.includes(p));
  const projection = covered.map((line, p) =>
    base.includes(p) ? [p] : base.filter(t => !line.has(t)));
  const buckets = new Map();
  for (const point of outside) {
    const [a, b] = projection[point];
    assert.equal(projection[point].length, 2);
    const key = a * pointCount + b;
    if (!buckets.has(key)) buckets.set(key, []);
    buckets.get(key).push(point);
  }
  assert.equal(buckets.size, q * (q - 1) / 2);

  const neighbors = covered.map(() => []);
  function add(a, b, parity, reason, anchor) {
    const edge = {a, b, parity, reason, anchor};
    neighbors[a].push({other: b, edge});
    neighbors[b].push({other: a, edge});
  }
  for (const copies of buckets.values()) {
    assert.equal(copies.length, 2);
    add(copies[0], copies[1], 1, 'same-projection');
  }
  for (const a of outside) {
    for (const b of covered[a]) {
      if (b < a || projection[b].length !== 2) continue;
      for (const [i, t] of projection[a].entries()) {
        const j = projection[b].indexOf(t);
        if (j !== -1) add(a, b, 1 ^ i ^ j, 'old-line', t);
      }
    }
  }

  const choices = Array(pointCount).fill(null);
  const parent = Array(pointCount).fill(null);
  let components = 0;
  function pathToRoot(start) {
    const path = [];
    for (let v = start; parent[v]; v = parent[v].from) path.push(parent[v].edge);
    return path;
  }
  function checkConflict(walk) {
    let at = walk[0].a;
    const start = at;
    let parity = 0;
    for (const edge of walk) {
      const {a, b, reason, anchor} = edge;
      if (reason === 'same-projection') {
        assert.deepEqual(projection[a], projection[b]);
        assert.equal(edge.parity, 1);
      } else {
        assert(covered[a].has(b));
        const i = projection[a].indexOf(anchor);
        const j = projection[b].indexOf(anchor);
        assert(i >= 0 && j >= 0);
        assert.equal(edge.parity, 1 ^ i ^ j);
      }
      parity ^= edge.parity;
      assert(at === a || at === b);
      at = at === a ? b : a;
    }
    assert.equal(at, start);
    assert.equal(parity, 1);
  }

  for (const root of outside) {
    if (choices[root] !== null) continue;
    components++;
    choices[root] = 0;
    const queue = [root];
    for (const v of queue) {
      for (const {other, edge} of neighbors[v]) {
        const choice = choices[v] ^ edge.parity;
        if (choices[other] === null) {
          choices[other] = choice;
          parent[other] = {from: v, edge};
          queue.push(other);
        } else if (choices[other] !== choice) {
          const walk = [{...edge, a: v, b: other}, ...pathToRoot(other),
            ...pathToRoot(v).reverse()];
          checkConflict(walk);
          return {status: 'inconsistent', walk};
        }
      }
    }
  }

  const aligned = [0, 1].map(color => {
    const byBasePoint = new Map(base.map(t => [t, [t]]));
    for (const p of outside) byBasePoint.get(projection[p][choices[p] ^ color]).push(p);
    return [...byBasePoint.values()];
  });
  const completed = completeLastClass(q, [...classes, ...aligned]);
  assert(completed.some(parallel => parallel.some(line =>
    line.length === q && base.every(p => line.includes(p)))));
  return {status: 'completed', components, completed};
}

function fromTriangle(order, chart) {
  const n = order - 1;
  const omittedRow = n - 3;
  const base = [n ** 2 + 2 * n, ...range(n).map(c => n * omittedRow + c)];
  return completeDeficiencyThree(order, triangleNet(n, chart, 3), base);
}

function negativeControl() {
  const q = 5;
  const rows = range(q).map(r => range(q).map(c => r * q + c));
  const cols = range(q).map(c => range(q).map(r => r * q + c));
  const fixed = range(q ** 2).map(p => Math.floor(p / q) === 0 ? p % q :
    p % q === 0 ? Math.floor(p / q) : null);
  let firstConflict;
  function inspect(matrix) {
    const symbols = range(q).map(t => rows.flat().filter(p => matrix[p] === t));
    const classes = [rows, cols, symbols];
    function seek(r, columns, used, pts) {
      if (r === q) {
        const result = completeDeficiencyThree(q, classes, pts);
        if (result.status === 'inconsistent') {
          firstConflict = {matrix: rows.map(row => row.map(p => matrix[p]).join('')),
            base: pts, walk: result.walk};
        }
        return;
      }
      for (const c of range(q)) {
        const p = r * q + c;
        const s = matrix[p];
        if (columns.includes(c) || used.includes(s)) continue;
        if (!firstConflict) seek(r + 1, [...columns, c], [...used, s], [...pts, p]);
      }
    }
    seek(0, [], [], []);
  }
  function latin(p, matrix) {
    if (p === q ** 2) return inspect(matrix);
    if (fixed[p] !== null) return latin(p + 1, matrix);
    const r = Math.floor(p / q);
    const c = p % q;
    for (const s of range(q)) {
      if (firstConflict) break;
      if (rows[r].some(k => matrix[k] === s) || cols[c].some(k => matrix[k] === s)) continue;
      matrix[p] = s;
      latin(p + 1, matrix);
      matrix[p] = null;
    }
  }
  latin(0, fixed.slice());
  assert(firstConflict, 'Expected a negative control with an available transversal');
  return firstConflict;
}


function report(result) {
  if (result.status === 'completed') {
    return {status: result.status, components: result.components, classes: result.completed.length,
      linesPerClass: result.completed[0].length};
  }
  return result;
}

const [command, orderText, path] = process.argv.slice(2);
const order = Number(orderText);
if (command === 'field') console.log(report(fromTriangle(order, fieldTriangle(order))));
else if (command === 'negative') console.log(JSON.stringify(negativeControl()));
else if (command === 'verify') {
  verifyDimacsAssignment(order - 1, path,
    {removed: 3 * (order - 1), bothSquares: true},
    chart => console.log(JSON.stringify(report(fromTriangle(order, chart)))));
} else throw new Error('Use field ORDER, negative, or verify ORDER MODEL');


