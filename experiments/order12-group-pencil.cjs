'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {checkAffineClasses} = require('./triangle-sat.cjs');
const n = 12;
const D = 10;
const all = Array.from({length: n}, (_, i) => i);
function build(group, visit) {
  const add = group === 'v4c3'
    ? (a, b) => 3 * (Math.floor(a / 3) ^ Math.floor(b / 3)) + (a + b) % 3
    : (a, b) => 6 * (Math.floor(a / 6) ^ Math.floor(b / 6)) + (a + b) % 6;
  const cells = [];
  for (const r of all.slice(1)) for (const c of all.slice(1)) {
    const s = add(r, c);
    if (s) cells.push({r, c, s});
  }
  assert.equal(cells.length, (n - 1) * D);
  let clauses = 0;
  const force = lits => {clauses++; visit?.(lits);};
  function one(lits) {
    assert.equal(lits.length, D);
    force(lits);
    for (let i = 0; i < D; i++) for (let j = i + 1; j < D; j++) {
      force([-lits[i], -lits[j]]);
    }
  }
  const id = (cell, color) => 1 + cell * D + color;
  const colors = Array.from({length: D}, (_, c) => c);
  for (const i of cells.keys()) one(colors.map(color => id(i, color)));
  for (const relation of ['r', 'c', 's']) {
    for (const index of all.slice(1)) {
      const fibre = [...cells.keys()].filter(i => cells[i][relation] === index);
      for (const color of colors) one(fibre.map(i => id(i, color)));
    }
  }
  [...cells.keys()].filter(i => cells[i].r === 1).forEach((i, color) => force([id(i, color)]));
  return {cells, variables: cells.length * D, clauses, id, add};
}

function checkExtensions(group, pencil, classes, add) {
  const oldRays = classes.map(parallel => parallel[0]);
  const rays = [...oldRays, ...pencil];
  const pointToRay = Array(n ** 2);
  for (const [index, ray] of rays.entries()) for (const p of ray) if (p) {
    assert.equal(pointToRay[p], undefined);
    pointToRay[p] = index;
  }
  for (const p of Array.from({length: n ** 2 - 1}, (_, i) => i + 1)) {
    assert(Number.isInteger(pointToRay[p]));
  }
  const candidates = pencil.map(() => []);
  let nodes = 0;
  let normalized = 0;
  const chosen = [0];
  const allLabels = (1 << n) - 1;
  const allRays = (1 << (n + 1)) - 1;
  function search(r, cols, symbols) {
    nodes++;
    if (r === n) {
      normalized++;
      for (const offset of all.slice(1)) {
        let seen = 0;
        const line = [];
        for (const [i, c] of chosen.entries()) {
          const p = n * i + add(c, offset);
          const ray = 1 << pointToRay[p];
          if (seen & ray) break;
          line.push(p);
          seen |= ray;
        }
        if (line.length === n) {
          const missing = 31 - Math.clz32(allRays ^ seen);
          assert(missing >= oldRays.length);
          candidates[missing - oldRays.length].push(line);
        }
      }
      return;
    }
    for (const c of all) {
      const k = add(r, c);
      if ((cols & (1 << c)) || (symbols & (1 << k))) continue;
      chosen.push(c);
      search(r + 1, cols | (1 << c), symbols | (1 << k));
      chosen.pop();
    }
  }
  search(1, 1, 1);
  const directions = candidates.map((lines, i) => {
    const supported = new Set(lines.flat());
    const firstUnsupported = Array.from({length: n ** 2}, (_, p) => p)
      .find(p => !pencil[i].includes(p) && !supported.has(p));
    return {direction: i, candidates: lines.length, supported: supported.size, firstUnsupported};
  });
  return {group, nodes, normalizedTransversals: normalized, directions};
}

const [command, group, path] = process.argv.slice(2);
assert(['v4c3','c2c6'].includes(group));
if (command === 'dimacs') {
  const content = [];
  const {variables, clauses} = build(group, lits => content.push(lits.join(' ') + ' 0'));
  fs.writeFileSync(path, 'p cnf ' + variables + ' ' + clauses + '\n' + content.join('\n') + '\n');
  console.log({group, variables, clauses});
} else if (command === 'verify' || command === 'extend') {
  const v = new Set(fs.readFileSync(path, 'utf8').split(/\r?\n/).filter(line => line.startsWith('v '))
    .flatMap(line => line.slice(2).trim().split(/\s+/).map(Number)));
  const {cells, id, add} = build(group, lits => assert(lits.some(lit => v.has(lit))));
  const seen = new Set([0]);
  const pencil = Array.from({length: D}, (_, color) => [0, ...cells.flatMap(({r,c}, i) =>
    v.has(id(i, color)) ? [n * r + c] : [])]);
  const points = all.flatMap(r => all.map(c => n * r + c));
  const classes = [p => Math.floor(p/n),p=> p%n,p=>add(Math.floor(p/n), p%n)].map(f =>
    all.map(k => points.filter(p => f(p) === k)));
  const covered = checkAffineClasses(n, classes);
  for (const line of pencil) {
    assert.equal(line.length, n);
    for (const p of line) {
      assert(line.every(other => !covered[p].has(other)));
      if (p) assert(!seen.has(p));
      seen.add(p);
    }
  }
  assert.equal(seen.size, 111);
  if (command === 'extend') console.log(JSON.stringify(checkExtensions(group, pencil, classes, add)));
  else console.log(JSON.stringify({group, pencil:pencil.map(line=>line.map(p=>(p%n).toString(12)).join(""))}));
} else throw new Error('Unknown command');



