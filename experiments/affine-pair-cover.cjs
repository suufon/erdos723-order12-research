'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const {checkAffineClasses} = require('./triangle-sat.cjs');
const {orthogonalBasis, rankOneDirections, rowBasis} = require('./affine-ternary-completion.cjs');

const range = n => Array.from({length: n}, (_, i) => i);

function pencilConstraints(classes, pencil, pointCount, byConstraint) {
  assert.equal(pencil.length, classes.length);
  const origin = pencil[0].find(point => pencil.every(ray => ray.includes(point)));
  assert.notEqual(origin, undefined, 'pencil lines must have a common point');
  const rayAt = new Int32Array(pointCount).fill(-1);
  const open = classes.map((lines, direction) => {
    const ray = pencil[direction];
    assert(lines.some(line => line.length === ray.length && ray.every(point => line.includes(point))),
      'pencil line is missing from its retained direction');
    for (const point of ray) {
      if (point === origin) continue;
      assert.equal(rayAt[point], -1, 'pencil lines meet off the origin');
      rayAt[point] = direction;
    }
    const covered = new Set(lines.flat());
    return range(pointCount).map(point => {
      if (covered.has(point)) return -1;
      return byConstraint.push([]) - 1;
    });
  });
  assert(rayAt.every((direction, point) => point === origin || direction >= 0));

  return points => {
    const rays = new Set(points.map(point => rayAt[point]));
    if (rays.has(-1) || rays.size !== points.length) return null;
    const direction = pencil.findIndex((_, d) => !rays.has(d));
    assert(direction >= 0);
    const columns = points.map(point => open[direction][point]);
    // Every different direction must meet each retained line once.
    if (columns.includes(-1) || classes.some((lines, d) => d !== direction &&
      lines.some(line => !line.some(point => points.includes(point))))) return null;
    return {columns, direction};
  };
}

function enumerate(q, classes, budget, pencil) {
  assert.equal(classes.length, q + 1);
  assert(classes.every(lines => lines.length <= q));
  const size = q * q;
  const paired = new Int32Array(size * size).fill(-1);
  const edgeIndex = (a, b) => Math.min(a, b) * size + Math.max(a, b);
  const known = classes.flatMap((lines, direction) => lines.map(line => ({line, direction})));
  const retained = new Uint8Array(size * size);
  for (const [i, {line, direction}] of known.entries()) {
    assert.equal(line.length, q);
    assert.equal(new Set(line).size, q);
    assert(line.every(x => Number.isInteger(x) && x >= 0 && x < size));
    const points = new Set(line);
    for (let j = 0; j < i; j++) {
      const other = known[j];
      assert.equal(other.line.filter(x => points.has(x)).length,
        direction === other.direction ? 0 : 1, 'invalid retained classes');
    }
    for (let j = 0; j < q; j++) for (let k = j + 1; k < q; k++) {
      retained[edgeIndex(line[j], line[k])] = 1;
    }
  }

  const neighbors = range(size).map(() => new Set());
  const byConstraint = [];
  for (let a = 0; a < size; a++) for (let b = a + 1; b < size; b++) {
    const index = edgeIndex(a, b);
    if (retained[index]) continue;
    paired[index] = byConstraint.length;
    byConstraint.push([]);
    neighbors[a].add(b);
    neighbors[b].add(a);
  }
  const residualPairs = byConstraint.length;
  const columnsFor = pencil ? pencilConstraints(classes, pencil, size, byConstraint) : () => ({columns: []});
  const lines = [];
  const path = [];
  let nodes = 0;
  function saveCandidate() {
    const candidate = columnsFor(path);
    if (!candidate) return;
    const {columns, direction} = candidate;
    for (const [i, a] of path.entries()) for (const b of path.slice(i + 1)) {
      const edge = paired[edgeIndex(a, b)];
      assert(edge >= 0);
      columns.push(edge);
    }
    for (const column of columns) byConstraint[column].push(lines.length);
    const mask = columns.reduce((bits, column) => bits | (1n << BigInt(column)), 0n);
    lines.push({points: path.slice(), mask, direction});
  }

  function visit(pool) {
    if (++nodes > budget) return false;
    if (path.length === q) {
      saveCandidate();
      return true;
    }
    for (let i = 0; i <= pool.length - (q - path.length); i++) {
      const v = pool[i];
      path.push(v);
      const finished = visit(pool.slice(i + 1).filter(w => neighbors[v].has(w)));
      path.pop();
      if (!finished) return false;
    }
    return true;
  }

  function visitTransversals(pools) {
    if (++nodes > budget) return false;
    if (!pools.length) {
      saveCandidate();
      return true;
    }
    const chosen = pools.reduce((shortest, pool) => pool.length < shortest.length ? pool : shortest);
    const remaining = pools.filter(pool => pool !== chosen);
    for (const v of chosen) {
      path.push(v);
      const finished = visitTransversals(remaining.map(pool => pool.filter(w => neighbors[v].has(w))));
      path.pop();
      if (!finished) return false;
    }
    return true;
  }

  // A missing line must meet every line of a full direction exactly once.
  const partition = pencil && classes.find(lines => lines.length === q);
  const enumerated = partition ? visitTransversals(partition) : visit(range(size));
  return {byConstraint, lines, nodes, enumerated, residualPairs};
}

function resolveClasses(q, classes, selected) {
  const pending = selected.slice();
  const finished = classes.map(lines => lines.slice());
  const disjoint = (a, b) => a.every(x => !b.includes(x));
  for (const group of [...finished.filter(lines => lines.length), ...finished.filter(lines => !lines.length)]) {
    if (group.length === q) continue;
    const seed = group[0] ?? pending.pop();
    assert(seed, 'missing line for an affine direction');
    if (!group.length) group.push(seed);
    for (let i = pending.length - 1; i >= 0; i--) {
      if (!disjoint(seed, pending[i])) continue;
      group.push(pending.splice(i, 1)[0]);
    }
    assert.equal(group.length, q);
  }
  assert.equal(pending.length, 0);
  assert(checkAffineClasses(q, finished).every(used => used.size === q * q - 1));
  return finished;
}

function codeFilter(q, p, classes, pencil, lines) {
  const size = q * q;
  const incidence = points => {
    const row = Array(size).fill(0);
    for (const point of points) row[point] = 1;
    return row;
  };
  function* incidenceRows() {
    for (const group of classes) for (const line of group) yield incidence(line);
    for (const line of lines) yield incidence(line.points);
  }
  const candidateCode = rowBasis(incidenceRows(), p);
  const stats = {candidateCodeRank: candidateCode.rank};
  if (candidateCode.rank < q * (q + 1) / 2) return {stats, rejected: 'candidate rank too low'};

  const forced = orthogonalBasis(size, p, candidateCode);
  const nonzero = row => row.some(Boolean);
  if (forced.some(vector => nonzero(candidateCode.reduce(vector)))) {
    return {stats, rejected: 'candidate code omits its orthogonal complement'};
  }
  const rays = pencil.map(incidence);
  const difference = (points, d) => incidence(points).map((x, i) => (x + p - rays[d][i]) % p);
  const fixed = classes.flatMap((group, d) => group.map(line => difference(line, d)));
  const known = rowBasis([...forced, ...fixed], p);
  const gap = q * (q - 1) / 2 - known.rank;
  stats.forcedDifferenceRank = known.rank;
  if (gap < 0) return {stats, rejected: 'forced difference rank too high'};
  if (gap > 1) return {stats};

  const extensions = gap === 0 ? [[]]
    : rankOneDirections(size, p, known, pencil, incidence).map(vector => [vector]);
  const residues = lines.map(({points, direction}) => known.reduce(difference(points, direction)));
  const eligible = extensions.map(vectors => {
    const extension = rowBasis(vectors, p);
    return Uint8Array.from(residues, residue => Number(!nonzero(extension.reduce(residue))));
  });
  stats.codeExtensions = extensions.length;
  return {stats, eligible};
}

function pairCover(q, classes, {enumerationBudget = 2000000, searchBudget = 200000, pencil, prime} = {}) {
  if (prime !== undefined) {
    assert(pencil && Number.isInteger(prime) && prime > 2 && prime % 2 && q % prime === 0 &&
      q % (prime * prime) !== 0 && range(Math.floor(Math.sqrt(prime)) + 1).slice(2)
        .every(d => prime % d !== 0), 'code pruning needs an odd prime dividing the order once');
  }
  const {byConstraint, lines, nodes, enumerated, residualPairs} =
    enumerate(q, classes, enumerationBudget, pencil);
  const stats = {residualPairs, candidates: lines.length, enumerationNodes: nodes};
  if (pencil) stats.directionConstraints = byConstraint.length - residualPairs;
  if (!enumerated) return {...stats, status: 'enumeration-budget'};
  if (byConstraint.some(choices => !choices.length)) {
    return {...stats, searchNodes: 0, status: 'excluded-by-completion'};
  }

  const code = prime === undefined ? {stats: {}} : codeFilter(q, prime, classes, pencil, lines);
  Object.assign(stats, code.stats);
  if (code.rejected) return {...stats, status: 'excluded-by-code', reason: code.rejected};
  const firstColumn = code.eligible ? residualPairs : 0;
  const pairColumns = (1n << BigInt(firstColumn)) - 1n;
  const full = ((1n << BigInt(byConstraint.length)) - 1n) ^ pairColumns;
  const constraintBits = byConstraint.map((_, column) => 1n << BigInt(column));
  const masks = lines.map(line => line.mask & full);
  const selected = [];
  let searchNodes = 0;
  function solve(used, allowed) {
    if (++searchNodes > searchBudget) return undefined;
    if (used === full) return selected.slice();
    let best;
    for (let i = firstColumn; i < byConstraint.length; i++) {
      if (used & constraintBits[i]) continue;
      const available = byConstraint[i].filter(j => (!allowed || allowed[j]) && !(used & masks[j]));
      if (!available.length) return null;
      if (!best || available.length < best.length) best = available;
      if (best.length === 1) break;
    }
    for (const index of best) {
      selected.push(lines[index].points);
      const result = solve(used | masks[index], allowed);
      selected.pop();
      if (result !== null) return result;
    }
    return null;
  }
  for (const allowed of code.eligible ?? [null]) {
    const answer = solve(0n, allowed);
    if (answer === undefined) return {...stats, searchNodes, status: 'search-budget'};
    if (!answer) continue;
    const completed = resolveClasses(q, classes, answer);
    return {...stats, searchNodes, status: 'completed', addedLines: answer.length, completed};
  }
  return {...stats, searchNodes, status: 'excluded-by-completion'};
}

function writePairCoverDimacs(q, classes, path, enumerationBudget = 2000000, pencil) {
  const {byConstraint, lines, nodes, enumerated, residualPairs} =
    enumerate(q, classes, enumerationBudget, pencil);
  if (!enumerated) return {status: 'enumeration-budget', enumerationNodes: nodes};
  const clauses = [];
  for (const options of byConstraint) {
    clauses.push(options.map(i => i + 1));
    for (const [i, a] of options.entries()) for (const b of options.slice(i + 1)) {
      clauses.push([-a - 1, -b - 1]);
    }
  }
  const dimacs = ['p cnf ' + lines.length + ' ' + clauses.length,
    ...clauses.map(clause => [...clause, 0].join(' '))];
  fs.writeFileSync(path, dimacs.join('\n') + '\n');
  return {status: 'encoded', variables: lines.length, clauses: clauses.length,
    residualPairs, enumerationNodes: nodes};
}

if (require.main === module) {
  const [, , input, cnf] = process.argv;
  assert(input, 'usage: node affine-pair-cover.cjs INPUT.json [OUTPUT.cnf]');
  const {order, classes, pencil, prime} = JSON.parse(fs.readFileSync(input, 'utf8'));
  assert(Number.isInteger(order) && order > 1);
  const result = cnf ? writePairCoverDimacs(order, classes, cnf, undefined, pencil)
    : pairCover(order, classes, {pencil, prime});
  console.log(JSON.stringify(result));
}

module.exports = {pairCover, writePairCoverDimacs};
