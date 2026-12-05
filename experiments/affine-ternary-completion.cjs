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
  }
  return {rank: basis.length, reduce};
}

function classesFromLabels(q, labels) {
  return labels.map(column => {
    const parallel = range(q).map(() => []);
    column.forEach((symbol, point) => parallel[symbol].push(point));
    return parallel;
  });
}

function transversals(q, classes, visit) {
  const labels = classes.slice(1).map(parallel => {
    const at = Array(q * q);
    parallel.forEach((line, id) => line.forEach(point => { at[point] = id; }));
    return at;
  });
  const used = labels.map(() => new Uint8Array(q));
  function choose(i, points) {
    if (i === q) {
      visit(points.slice());
      return;
    }
    for (const point of classes[0][i]) {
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

function exactCover(q, lines) {
  const byPoint = range(q * q).map(() => []);
  lines.forEach(line => line.forEach(point => byPoint[point].push(line)));
  const used = new Uint8Array(q * q);
  function search(cover) {
    if (cover.length === q) return cover.slice();
    let choices;
    for (let point = 0; point < used.length; point++) {
      if (used[point]) continue;
      const available = byPoint[point].filter(line => line.every(x => !used[x]));
      if (choices === undefined || available.length < choices.length) choices = available;
      if (!choices.length) return null;
    }
    for (const line of choices) {
      line.forEach(x => { used[x] = 1; });
      cover.push(line);
      const result = search(cover);
      if (result) return result;
      cover.pop();
      line.forEach(x => { used[x] = 0; });
    }
    return null;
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
  if (basis.rank < cap) return {...result, status: 'rank-below-cap'};
  const groups = new Map();
  let transverseLines = 0;
  transversals(q, classes, line => {
    transverseLines++;
    const representative = basis.reduce(incidence(line));
    const key = representative.join(',');
    if (!groups.has(key)) groups.set(key, {representative, lines: []});
    groups.get(key).lines.push(line);
  });
  const covers = [...groups.values()].map(({representative, lines}) =>
    ({representative, cover: exactCover(q, lines)})).filter(group => group.cover);
  const wanted = q + 1 - classes.length;
  const chosen = clique(covers, wanted, (a, b) => dot(a.representative, b.representative, p) === 1);
  const stats = {...result, transverseLines, occupiedCosets: groups.size, cosetsWithCover: covers.length};
  if (!chosen) return {...stats, status: 'excluded-by-completion'};
  const completed = [...classes, ...chosen.map(group => group.cover)];
  assert(checkAffineClasses(q, completed).every(pairs => pairs.size === q * q - 1));
  return {...stats, status: 'completed', lines: completed.length * q};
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

if (require.main === module) {
  for (const q of [3, 7, 11]) {
    const points = range(q).flatMap(r => range(q).map(c => [r, c]));
    const labels = [points.map(([r]) => r),
      ...range(q - 2).map(a => points.map(([r, c]) => mod(c - a * r, q)))];
    const result = auditNet(q, q, classesFromLabels(q, labels));
    assert.equal(result.status, 'completed');
    console.log(JSON.stringify(result));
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
}

module.exports = {auditNet};
