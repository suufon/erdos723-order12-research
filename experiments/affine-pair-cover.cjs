'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const {checkAffineClasses} = require('./triangle-sat.cjs');

const range = n => Array.from({length: n}, (_, i) => i);

function enumerate(q, classes, budget) {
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
  const byEdge = [];
  for (let a = 0; a < size; a++) for (let b = a + 1; b < size; b++) {
    const index = edgeIndex(a, b);
    if (retained[index]) continue;
    paired[index] = byEdge.length;
    byEdge.push([]);
    neighbors[a].add(b);
    neighbors[b].add(a);
  }
  const lines = [];
  const path = [];
  let nodes = 0;
  function visit(pool) {
    if (++nodes > budget) return false;
    if (path.length === q) {
      const edges = [];
      for (const [i, a] of path.entries()) for (const b of path.slice(i + 1)) {
        const edge = paired[edgeIndex(a, b)];
        assert(edge >= 0);
        edges.push(edge);
        byEdge[edge].push(lines.length);
      }
      const mask = edges.reduce((bits, edge) => bits | (1n << BigInt(edge)), 0n);
      lines.push({points: path.slice(), mask});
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
  const enumerated = visit(range(size));
  return {byEdge, lines, nodes, enumerated};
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

function pairCover(q, classes, {enumerationBudget = 2000000, searchBudget = 200000} = {}) {
  const {byEdge, lines, nodes, enumerated} = enumerate(q, classes, enumerationBudget);
  const stats = {residualPairs: byEdge.length, candidates: lines.length, enumerationNodes: nodes};
  if (!enumerated) return {...stats, status: 'enumeration-budget'};

  const full = (1n << BigInt(byEdge.length)) - 1n;
  const edgeBits = byEdge.map((_, edge) => 1n << BigInt(edge));
  const selected = [];
  let searchNodes = 0;
  function solve(used) {
    if (++searchNodes > searchBudget) return undefined;
    if (used === full) return selected.slice();
    let best;
    for (const [i, choices] of byEdge.entries()) {
      if (used & edgeBits[i]) continue;
      const available = choices.filter(j => !(used & lines[j].mask));
      if (!available.length) return null;
      if (!best || available.length < best.length) best = available;
      if (best.length === 1) break;
    }
    for (const index of best) {
      selected.push(lines[index].points);
      const result = solve(used | lines[index].mask);
      selected.pop();
      if (result !== null) return result;
    }
    return null;
  }
  const answer = solve(0n);
  if (!answer) return {...stats, searchNodes,
    status: answer === undefined ? 'search-budget' : 'excluded-by-completion'};
  const completed = resolveClasses(q, classes, answer);
  return {...stats, searchNodes, status: 'completed', addedLines: answer.length, completed};
}

function writePairCoverDimacs(q, classes, path, enumerationBudget = 2000000) {
  const {byEdge, lines, nodes, enumerated} = enumerate(q, classes, enumerationBudget);
  if (!enumerated) return {status: 'enumeration-budget', enumerationNodes: nodes};
  const clauses = [];
  for (const options of byEdge) {
    clauses.push(options.map(i => i + 1));
    for (const [i, a] of options.entries()) for (const b of options.slice(i + 1)) {
      clauses.push([-a - 1, -b - 1]);
    }
  }
  const dimacs = ['p cnf ' + lines.length + ' ' + clauses.length,
    ...clauses.map(clause => [...clause, 0].join(' '))];
  fs.writeFileSync(path, dimacs.join('\n') + '\n');
  return {status: 'encoded', variables: lines.length, clauses: clauses.length,
    residualPairs: byEdge.length, enumerationNodes: nodes};
}

if (require.main === module) {
  const [, , input, cnf] = process.argv;
  assert(input, 'usage: node affine-pair-cover.cjs INPUT.json [OUTPUT.cnf]');
  const {order, classes} = JSON.parse(fs.readFileSync(input, 'utf8'));
  assert(Number.isInteger(order) && order > 1);
  const result = cnf ? writePairCoverDimacs(order, classes, cnf) : pairCover(order, classes);
  console.log(JSON.stringify(result));
}

module.exports = {pairCover, writePairCoverDimacs};
