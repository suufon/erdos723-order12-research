'use strict';

const assert = require('node:assert/strict');
const {checkAffineClasses, fieldTriangle, projectiveLines, selectMobile,
  verifyDimacsAssignment} = require('./triangle-sat.cjs');
const {covers, rowBasis} = require('./affine-ternary-completion.cjs');
const {pairCover} = require('./affine-pair-cover.cjs');

const range = n => Array.from({length: n}, (_, i) => i);
const mod = (x, p) => (x % p + p) % p;
const dot = (a, b, p) => mod(a.reduce((acc, x, i) => acc + x * b[i], 0), p);

function shortenedCoset(q, p, points, pencil, differenceBasis, representative) {
  const checks = [...pencil, ...differenceBasis.basis.map(({values}) => values)];
  const equations = checks.map(check => [
    ...points.map(i => check[i]), mod(-dot(check, representative, p), p),
  ]);
  const {basis} = rowBasis(equations, p);
  if (basis.some(({pivot}) => pivot === points.length)) return {dimension: null, lines: []};
  const leading = new Set(basis.map(({pivot}) => pivot));
  const free = range(points.length).filter(i => !leading.has(i));
  // The pivot equation is homogeneous if we leave the augmented coordinate at zero.
  function solve(vector) {
    for (let j = basis.length - 1; j >= 0; j--) {
      const {pivot, values} = basis[j];
      vector[pivot] = mod(-dot(values, vector, p), p);
    }
    return vector.slice(0, points.length);
  }
  const inputs = Array(points.length + 1).fill(0);
  inputs[points.length] = 1;
  const particular = solve(inputs);
  const kernel = free.map(i => {
    const unit = Array(points.length + 1).fill(0);
    unit[i] = 1;
    return solve(unit);
  });
  if (2 ** free.length > 200000) return {dimension: free.length};
  const lines = [];
  function visit(i, values) {
    if (i !== kernel.length) {
      // Free coordinates themselves must be binary.
      visit(i + 1, values);
      visit(i + 1, values.map((x, j) => mod(x + kernel[i][j], p)));
      return;
    }
    if (values.some(x => x > 1)) return;
    const line = points.filter((_, j) => values[j] === 1);
    if (line.length === q) lines.push(line);
  }
  visit(0, particular);
  return {dimension: free.length, lines};
}

function completeFromNet(q, classes, pencil, origin = 0) {
  const size = q * q;
  const missing = range(q + 1).filter(d => classes[d].length < q);
  assert(missing.length > 0 && q > (missing.length - 1) ** 2);
  const reject = reason => ({status: 'excluded-by-completion', method: 'uncovered-pairs', reason});
  const original = checkAffineClasses(q, classes.filter(lines => lines.length === q));
  const neighbors = original.map((used, a) =>
    new Set(range(size).filter(b => a !== b && !used.has(b))));
  const reconstructed = range(q + 1).map(() => []);
  const touched = range(size).map(() => new Set());
  const key = line => line.slice().sort((a, b) => a - b).join(',');
  const transversals = [];
  let checkedPairs = 0;
  for (let x = 0; x < size; x++) {
    for (const y of neighbors[x]) {
      if (y <= x || touched[x].has(y)) continue;
      checkedPairs++;
      const common = [...neighbors[x]].filter(z => neighbors[y].has(z));
      let first;
      let multiple = false;
      function choose(path, pool) {
        if (path.length === q) {
          if (first) multiple = true;
          else first = path;
          return;
        }
        for (let i = 0; i <= pool.length - (q - path.length) && !multiple; i++) {
          const z = pool[i];
          choose([...path, z], pool.slice(i + 1).filter(w => neighbors[z].has(w)));
        }
      }
      choose([x, y], common);
      if (!first || multiple) return reject('an uncovered pair lacks a unique transversal');

      for (const a of first) for (const b of first) {
        if (a === b) continue;
        if (touched[a].has(b)) return reject('transversals reuse an uncovered pair');
        touched[a].add(b);
      }
      transversals.push(first);
    }
  }
  if (!pencil) {
    const rays = transversals.filter(line => line.includes(origin));
    if (rays.length !== missing.length) return reject('incorrect number of new lines through origin');
    pencil = [];
    missing.forEach((d, i) => { pencil[d] = rays[i]; });
  }
  const pencilKeys = pencil.map(key);
  for (const line of transversals) {
    const direction = line.includes(origin)
      ? missing.filter(d => key(line) === pencilKeys[d])
      : missing.filter(d => line.every(point => !pencil[d].includes(point)));
    if (direction.length !== 1) return reject('transversal conflicts with the fixed pencil');
    reconstructed[direction[0]].push(line);
  }
  for (const d of missing) {
    const lines = reconstructed[d];
    if (lines.length !== q || new Set(lines.flat()).size !== size) {
      return reject('reconstructed direction does not partition the points');
    }
    const keys = new Set(lines.map(key));
    if (!classes[d].every(line => keys.has(key(line)))) {
      return reject('reconstruction omits a retained line');
    }
  }
  const completed = classes.map((lines, d) => lines.length === q ? lines : reconstructed[d]);
  assert(checkAffineClasses(q, completed).every(pairs => pairs.size === size - 1));
  return {status: 'completed', method: 'uncovered-pairs', unique: true, checkedPairs,
    transverseLines: missing.reduce((sum, d) => sum + reconstructed[d].length, 0)};
}

function completeFromTriangle(q, p, chart, ids) {
  assert(q % p === 0 && q % (p * p) !== 0 && p % 2);
  const n = q - 1;
  const side = ids.length;
  const origin = n * n + 3 * n;
  const projective = projectiveLines(n, chart, ids);
  const infinity = new Map(projective[side].map((point, i) => [point, i]));
  const affine = range(q * q + q + 1).filter(i => !infinity.has(i));
  const number = new Map(affine.map((point, i) => [point, i]));
  const pencil = Array(q + 1);
  const classes = range(q + 1).map(() => []);
  for (const [index, line] of projective.entries()) {
    if (index === side) continue;
    const direction = line.filter(point => infinity.has(point));
    assert.equal(direction.length, 1);
    const d = infinity.get(direction[0]);
    const points = line.filter(point => !infinity.has(point)).map(point => number.get(point));
    classes[d].push(points);
    if (line.includes(origin)) {
      assert.equal(pencil[d], undefined);
      pencil[d] = points;
    }
  }
  assert.equal(pencil.filter(Boolean).length, q + 1);
  const vector = line => {
    const row = Array(q * q).fill(0);
    for (const point of line) row[point] = 1;
    return row;
  };
  const rays = pencil.map(vector);
  const differences = classes.flatMap((lines, d) => lines.map(line =>
    vector(line).map((x, i) => mod(x - rays[d][i], p))));
  const basis = rowBasis(differences, p);
  const cap = q * (q - 1) / 2;
  const result = {q, givenLines: projective.length, differenceRank: basis.rank, cap};
  const deficits = classes.filter(lines => lines.length < q).map(lines => q - lines.length);
  const smallDeletion = q === 12 && p === 3 &&
    q * q + q + 1 - projective.length <= 20 && deficits.length <= 5;
  const oneRankGap = deficits.length === 3 && deficits.every(d => d >= q - q / p);
  const minimum = smallDeletion || deficits.length < 3 ? cap : cap - Number(oneRankGap);
  if (basis.rank > cap || (deficits.length <= 3 || smallDeletion) && basis.rank < minimum) {
    return {...result, status: 'excluded-by-rank'};
  }
  if (deficits.length >= 3 && q > (deficits.length - 1) ** 2) {
    return {...result, ...completeFromNet(q, classes, pencil, number.get(origin))};
  }
  if (deficits.length >= 5) {
    const {completed, ...cover} = pairCover(q, classes, {pencil, prime: p});
    return {...result, ...cover, method: 'pair-cover'};
  }
  if (basis.rank < cap) return {...result, status: 'rank-below-cap'};
  const report = [];
  let unique = true;
  let undecided = false;
  for (const [d, lines] of classes.entries()) {
    const deficit = q - lines.length;
    if (!deficit) continue;
    const covered = [...new Set(lines.flat())];
    assert.equal(covered.length, lines.length * q);
    const seen = new Set(covered);
    const open = range(q * q).filter(i => !seen.has(i));
    const search = shortenedCoset(q, p, open, rays, basis, rays[d]);
    report.push({deficit, dimension: search.dimension, candidates: search.lines?.length});
    if (!search.lines) {
      undecided = true;
      continue;
    }
    const completions = covers(q * q, search.lines, covered);
    const first = completions.next().value;
    if (!first) return {...result, directions: report, status: 'excluded-by-completion'};
    if (!completions.next().done) unique = false;
    lines.push(...first);
  }
  if (undecided) return {...result, directions: report, status: 'enumeration-budget'};
  assert(checkAffineClasses(q, classes).every(pairs => pairs.size === q * q - 1));
  return {...result, directions: report, status: 'completed', unique};
}

if (require.main === module) {
  const [, , order, prime, deficit, ...flags] = process.argv;
  const rowDeficits = flags.find(flag => flag.startsWith('omit='))?.slice(5).split('-').map(Number);
  const nonDesargues = flags.includes('non-desargues');
  const pencilLex = flags.includes('pencil-lex');
  const centerCase = flags.find(flag => flag.startsWith('center='))?.slice(7);
  const [solution, rowCase] = flags.filter(flag =>
    !['non-desargues', 'pencil-lex'].includes(flag) && !flag.startsWith('omit=') && !flag.startsWith('center='));
  const q = Number(order);
  const p = Number(prime);
  const removed = Number(deficit);
  assert(Number.isInteger(q) && Number.isInteger(p) && Number.isInteger(removed));
  const options = {removed, rectangle: !rowDeficits, rowDeficits, bothSquares: true, exactPairs: true,
    longestRow: Boolean(rowCase), rowCase, nonDesargues, centerCase, pencilLex};
  const ids = selectMobile(q - 1, removed, options.rectangle, rowDeficits).ids;
  if (solution && solution !== '-') {
    verifyDimacsAssignment(q - 1, solution, options, chart =>
      console.log(JSON.stringify(completeFromTriangle(q, p, chart, ids))));
  } else {
    assert.equal(q, p, 'a decoded solution is required for a non-prime order');
    const {L, M, B} = fieldTriangle(q);
    const chart = {L, M: ids.map(i => M[i]), B: B.map(row => ids.map(i => row[i]))};
    console.log(JSON.stringify(completeFromTriangle(q, p, chart, ids)));
  }
}

module.exports = {completeFromNet, completeThreeDirections: completeFromNet};
