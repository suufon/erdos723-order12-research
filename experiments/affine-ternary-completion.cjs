'use strict';

const assert = require('node:assert/strict');
const {bckSquares} = require('./check-bck-five-mols.cjs');
const {checkAffineClasses} = require('./triangle-sat.cjs');

const range = n => Array.from({length: n}, (_, i) => i);
const mod = (x, p) => (x % p + p) % p;
const dot = (a, b, p) => mod(a.reduce((sum, x, i) => sum + x * b[i], 0), p);

function rowBasis(vectors, p) {
  const basis = [];
  function reduce(vector) {
    const row = vector.slice();
    for (const {pivot, values} of basis) {
      const factor = row[pivot];
      if (!factor) continue;
      for (let i = pivot; i < row.length; i++) row[i] = mod(row[i] - factor * values[i], p);
    }
    return row;
  }
  for (const vector of vectors) {
    const row = reduce(vector);
    const pivot = row.findIndex(x => x !== 0);
    if (pivot < 0) continue;
    const inverse = range(p).find(x => x * row[pivot] % p === 1);
    assert(inverse);
    basis.push({pivot, values: row.map(x => x * inverse % p)});
    if (basis.length === row.length) break;
  }
  return {rank: basis.length, reduce, basis};
}

function classesFromLabels(q, labels) {
  return labels.map(column => {
    const parallel = range(q).map(() => []);
    column.forEach((symbol, point) => parallel[symbol].push(point));
    return parallel;
  });
}

function transversals(q, classes, visit, origin) {
  const labels = classes.slice(1).map(parallel => {
    const at = Array(q * q);
    parallel.forEach((line, id) => line.forEach(point => { at[point] = id; }));
    return at;
  });
  const used = labels.map(() => new Uint8Array(q));
  const rows = classes[0].map(line => origin !== undefined && line.includes(origin) ? [origin] : line);
  function choose(i, points) {
    if (i === q) {
      visit(points.slice());
      return;
    }
    for (const point of rows[i]) {
      if (labels.some((label, d) => used[d][label[point]])) continue;
      labels.forEach((label, d) => { used[d][label[point]] = 1; });
      points.push(point);
      choose(i + 1, points);
      points.pop();
      labels.forEach((label, d) => { used[d][label[point]] = 0; });
    }
  }
  choose(0, []);
}

function covers(pointCount, lines, usedPoints = []) {
  const byPoint = range(pointCount).map(() => []);
  lines.forEach(line => line.forEach(point => byPoint[point].push(line)));
  const used = new Uint8Array(pointCount);
  usedPoints.forEach(point => { used[point] = 1; });
  function* search(cover) {
    let choices;
    for (let point = 0; point < pointCount; point++) {
      if (used[point]) continue;
      const available = byPoint[point].filter(line => line.every(x => !used[x]));
      if (choices === undefined || available.length < choices.length) choices = available;
      if (!choices.length) return;
    }
    if (choices === undefined) {
      yield cover.slice();
      return;
    }
    for (const line of choices) {
      line.forEach(x => { used[x] = 1; });
      cover.push(line);
      yield* search(cover);
      cover.pop();
      line.forEach(x => { used[x] = 0; });
    }
  }
  return search([]);
}

function clique(candidates, size, adjacent) {
  if (size === 0) return [];
  for (let i = 0; i <= candidates.length - size; i++) {
    const first = candidates[i];
    const tail = clique(candidates.slice(i + 1).filter(other => adjacent(first, other)),
      size - 1, adjacent);
    if (tail) return [first, ...tail];
  }
  return null;
}

function orthogonalBasis(pointCount, p, {basis}) {
  const pivotSet = new Set(basis.map(({pivot}) => pivot));
  return range(pointCount).filter(i => !pivotSet.has(i)).map(i => {
    const vector = Array(pointCount).fill(0);
    vector[i] = 1;
    for (let j = basis.length - 1; j >= 0; j--) {
      const {pivot, values} = basis[j];
      vector[pivot] = mod(-dot(vector, values, p), p);
    }
    return vector;
  });
}

function rankOneDirections(pointCount, p, differenceBasis, pencil, incidence) {
  const gauge = differenceBasis.basis.map(({pivot}) => incidence([pivot]));
  const equations = [...differenceBasis.basis.map(({values}) => values),
    ...pencil.map(incidence), ...gauge];
  const nullspace = orthogonalBasis(pointCount, p, rowBasis(equations, p));
  assert.equal(nullspace.length, 2);
  const [a, b] = nullspace;
  const lines = [b, ...range(p).map(t => a.map((x, i) => mod(x + t * b[i], p)))];
  return lines.filter(vector => dot(vector, vector, p) === 0);
}

function completeWithCode(q, p, known, candidates, direction, fixed = []) {
  const extension = direction ? rowBasis([direction], p) : null;
  const reduce = vector => extension ? extension.reduce(vector) : vector;
  const requirements = new Map(fixed.map(({line, representative}) =>
    [reduce(representative).join(','), line]));
  assert.equal(requirements.size, fixed.length);
  const groups = new Map();
  for (const {line, representative} of candidates) {
    if (direction && dot(representative, direction, p) !== 0) continue;
    const reduced = reduce(representative);
    const key = reduced.join(',');
    if (fixed.length && !requirements.has(key)) continue;
    if (!groups.has(key)) groups.set(key, {representative: reduced, lines: []});
    groups.get(key).lines.push(line);
  }
  const filled = [...groups].map(([key, {representative, lines}]) => {
    const forced = requirements.get(key);
    const cover = covers(q * q, lines, forced).next().value;
    if (cover && forced) cover.push(forced);
    return {representative, cover};
  }).filter(group => group.cover);
  const wanted = q + 1 - known.length;
  const chosen = clique(filled, wanted, (a, b) => dot(a.representative, b.representative, p) === 1);
  const stats = {occupiedCosets: groups.size, cosetsWithCover: filled.length};
  if (!chosen) return {...stats, status: 'excluded-by-completion'};
  const completed = [...known, ...chosen.map(group => group.cover)];
  assert(checkAffineClasses(q, completed).every(pairs => pairs.size === q * q - 1));
  return {...stats, status: 'completed', lines: completed.length * q};
}

// The rank formula applies when the odd prime p divides q exactly once.
function auditNet(q, p, classes) {
  assert(q % p === 0 && q % (p * p) !== 0 && p % 2 === 1);
  assert(classes.length > 0 && classes.length <= q + 1);
  checkAffineClasses(q, classes);
  const incidence = points => {
    const row = Array(q * q).fill(0);
    for (const x of points) row[x] = 1;
    return row;
  };
  const rows = classes.map(parallel => parallel.map(incidence));
  const differences = rows.flatMap(parallel =>
    parallel.slice(1).map(row => row.map((x, i) => mod(x - parallel[0][i], p))));
  const basis = rowBasis(differences, p);
  const cap = q * (q - 1) / 2;
  const result = {q, classes: classes.length, affineRank: rowBasis(rows.flat(), p).rank,
    differenceRank: basis.rank, cap};

  if (basis.rank > cap) return {...result, status: 'excluded-by-rank'};
  if (basis.rank < cap - 1) return {...result, status: 'rank-below-one-gap'};
  const candidates = [];
  transversals(q, classes, line => {
    const representative = basis.reduce(incidence(line));
    candidates.push({line, representative});
  });
  const stats = {...result, transverseLines: candidates.length};
  if (basis.rank === cap) return {...stats, ...completeWithCode(q, p, classes, candidates, null)};

  const point = 0;
  const knownPencil = classes.map(parallel => parallel.find(line => line.includes(point)));
  const used = [...new Set(knownPencil.flat())];
  const throughPoint = candidates.filter(({line}) => line.includes(point));
  const outsidePoint = new Map(throughPoint.map(candidate =>
    [candidate.line.filter(x => x !== point), candidate]));
  let checkedPencils = 0;
  let checkedExtensions = 0;
  for (const pieces of covers(q * q, [...outsidePoint.keys()], used)) {
    checkedPencils++;
    const pencil = pieces.map(piece => outsidePoint.get(piece));
    const directions = rankOneDirections(q * q, p, basis,
      [...knownPencil, ...pencil.map(({line}) => line)], incidence);
    for (const direction of directions) {
      checkedExtensions++;
      const attempt = completeWithCode(q, p, classes, candidates, direction, pencil);
      if (attempt.status === 'completed') return {...stats, checkedPencils, checkedExtensions, ...attempt};
    }
  }
  return {...stats, checkedPencils, checkedExtensions, status: 'excluded-by-completion'};
}

function auditDirectionGraph() {
  const vertices = range(81).map(i => range(4).map(j => Math.floor(i / 3 ** j) % 3));
  const norm = v => mod(v[0] ** 2 + v[1] ** 2 + v[2] ** 2 + 2 * v[3] ** 2, 3);
  const neighbors = vertices.map(a => vertices.map(b => norm(a.map((x, k) => x - b[k])) === 1));
  assert(neighbors.every(row => row.filter(Boolean).length === 30));
  const bySize = Array(7).fill(0);
  function count(size, candidates) {
    bySize[size]++;
    for (const [i, v] of candidates.entries()) {
      count(size + 1, candidates.slice(i + 1).filter(w => neighbors[v][w]));
    }
  }
  count(0, range(81));
  assert.deepEqual(bySize, [1, 81, 1215, 3645, 2430, 972, 162]);
  return {directionGraph: {vertices: vertices.length, degree: 30, cliquesBySize: bySize}};
}

function auditOneRankShortGeometry() {
  const vectors = range(3 ** 6).map(index => range(6).map(j => Math.floor(index / 3 ** j) % 3));
  const directions = vectors.filter(v => v.find(x => x) === 1 && dot(v, v, 3) === 0);
  assert.equal(directions.length, 112);
  let checkedQuotients = 0;
  for (const direction of directions) {
    const pivot = direction.indexOf(1);
    for (const value of range(3)) {
      // Set one coordinate to zero to choose a unique representative modulo the line.
      const vertices = vectors.filter(v => v[pivot] === 0 && dot(v, direction, 3) === value);
      assert.equal(vertices.length, 81);
      for (const a of vertices) {
        let neighbors = 0;
        for (const b of vertices) {
          let distance = 0;
          for (let j = 0; j < 6; j++) distance += (a[j] - b[j]) ** 2;
          if (distance % 3 === 1) neighbors++;
        }
        assert.equal(neighbors, 30);
      }
      checkedQuotients++;
    }
  }
  assert.equal(checkedQuotients, 336);
  return {rank65: {projectiveDirections: directions.length, liftsPerDirection: 3,
    checkedQuotients}};
}

if (require.main === module) {
  for (const q of [3, 7, 11]) {
    const points = range(q).flatMap(r => range(q).map(c => [r, c]));
    const labels = [points.map(([r]) => r),
      ...range(q - 2).map(a => points.map(([r, c]) => mod(c - a * r, q)))];
    const classes = classesFromLabels(q, labels);
    const result = auditNet(q, q, classes);
    assert.equal(result.status, 'completed');
    console.log(JSON.stringify(result));
    const oneRankShort = auditNet(q, q, classes.slice(0, -1));
    assert.equal(oneRankShort.differenceRank, oneRankShort.cap - 1);
    assert.equal(oneRankShort.status, 'completed');
    console.log(JSON.stringify(oneRankShort));
  }
  for (const [family, squares] of bckSquares().entries()) {
    const q = 12;
    const base = [range(q * q).map(x => Math.floor(x / q)), range(q * q).map(x => x % q)];
    const result = auditNet(q, 3, classesFromLabels(q, [...base, ...squares]));
    assert.equal(result.differenceRank, 66);
    assert.equal(result.status, 'excluded-by-completion');
    console.log(JSON.stringify({family: family + 1, ...result}));
  }
  console.log(JSON.stringify(auditDirectionGraph()));
  console.log(JSON.stringify(auditOneRankShortGeometry()));
}

module.exports = {auditNet, classesFromLabels, covers, orthogonalBasis, rankOneDirections, rowBasis, transversals};
