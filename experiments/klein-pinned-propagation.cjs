'use strict';

const assert = require('node:assert/strict');
const { readFileSync, writeFileSync } = require('node:fs');
const { groupTable } = require('./group12-transversals.cjs');

const field = [0, 1, 2, 3];
const alpha = [0, 3, 1, 2];
const strips = Array.from({ length: 8 }, (_, i) => i);
const cellStrips = field.flatMap(r => field.map(c => [r ^ alpha[c], 4 + (r ^ alpha[c] ^ c)]));
const packed = xs => xs.reduce((sum, value, i) => sum + (BigInt(value) << BigInt(5 * i)), 0n);
const bit = i => 1n << BigInt(i);
const eligible = (a, b) => a.every((value, i) => value !== b[i]);

function stripValues() {
  const profiles = new Map();
  for (let a = 0; a < 8; a++) {
    for (let b = a; b < 8; b++) {
      for (let c = b; c < 8; c++) {
        const coeff = strips.map(i => +(a === i) + +(b === i) + +(c === i));
        profiles.set(cellStrips.map(([u, v]) => coeff[u] + coeff[v]).join(''), packed(coeff));
      }
    }
  }
  return profiles;
}

function fiber(name, cell) {
  const table = groupTable(name);
  const q = name === 'abelian' ? x => Math.floor(x / 3) : x => 2 * Math.floor(x / 6) + x % 2;
  return table.flatMap((row, r) =>
    row.flatMap((s, c) => 4 * q(r) + q(c) === cell ? [[r, c, s]] : []));
}

function remapSeed(records, firstCell, firstPoints) {
  const seed = records.results[0];
  assert(seed && seed.cell === firstCell && seed.status === 'sat');
  const order = [];
  firstPoints.forEach((a, i) => {
    if (!order.includes(i)) {
      order.push(i, ...firstPoints.flatMap((b, j) => eligible(a, b) ? [j] : []));
    }
  });
  assert.equal(new Set(order).size, 9);
  return seed.placements.map(round => round.map(line => line.map(p => order[p])));
}

function verifySeed(rounds, cell, points, layout) {
  const visits = points.map(() => cellStrips.map(() => 0));
  const pairs = points.map(() => points.map(() => 0));
  for (const [k, round] of layout.entries()) {
    assert.equal(new Set(round.flat()).size, 9);
    assert.equal(round.flat().length, 9);
    for (const [l, line] of round.entries()) {
      const profile = rounds[k][l];
      assert.equal(line.length, profile[cell]);
      for (const [i, p] of line.entries()) {
        for (const q of line.slice(i + 1)) pairs[Math.min(p, q)][Math.max(p, q)]++;
        profile.forEach((count, j) => { visits[p][j] += count; });
      }
    }
  }
  const [a, b] = cellStrips[cell];
  for (const [p, point] of points.entries()) {
    visits[p].forEach((count, j) => {
      const [u, v] = cellStrips[j];
      assert.equal(count, 6 + 3 * +(a === u) + 3 * +(b === v));
    });
    points.slice(p + 1).forEach((q,i) => assert.equal(pairs[p][p+1+i], +eligible(point, q)));
  }
}


function domainData(rounds, firstPoints, secondPoints, layout, secondCell) {
  const [stripA, stripB] = cellStrips[secondCell];
  const values = stripValues();
  const choices = rounds.map((round, k) => round.flatMap((profile, l) => {
    if (!profile[secondCell]) return [];
    const code = values.get(profile.join(''));
    assert.notEqual(code, undefined);
    const hits = firstPoints.map((_, p) => +layout[k][l].includes(p));
    return [{ mask: bit(12 * k + l), signature: code + (packed(hits) << 40n) }];
  }));

  function visit(k, end, signature, mask, callback) {
    if (k === end) {
      callback(signature, mask);
      return;
    }
    for (const choice of choices[k]) {
      visit(k + 1, end, signature + choice.signature, mask | choice.mask, callback);
    }
  }

  const firstHalf = new Map();
  visit(0, 5, 0n, 0n, (signature, mask) => {
    if (!firstHalf.has(signature)) firstHalf.set(signature, []);
    firstHalf.get(signature).push(mask);
  });
  const memo = new Map();
  return secondPoints.map(point => {
    const expected = packed(firstPoints.map(other => +eligible(other, point)));
    if (memo.has(expected)) return memo.get(expected);
    const targets = Array.from({ length: 7 }, (_, offset) => (expected << 40n) +
      packed(strips.map(i => (i < 4 ? offset : 6 - offset) + ((i === stripA || i === stripB) ? 3 : 0))));
    const result = [];
    visit(5, 10, 0n, 0n, (signature, mask) => {
      for (const target of targets) {
        const candidates = firstHalf.get(target - signature);
        if (candidates) for (const other of candidates) result.push(other | mask);
      }
    });
    memo.set(expected, result);
    return result;
  });
}

function place(rounds, secondCell, points, domains, maxNodes) {
  let once = 0n, double = 0n;
  for (const [i, m] of rounds.flat().entries()) {
    if (m[secondCell] === 1) once |= bit(i);
    if (m[secondCell] === 2) double |= bit(i);
    assert(m[secondCell] <= 2);
  }
  const queue = points.map((_, p) => p);
  const solution = queue.map(() => 0n);
  const edges = points.map(a => points.map(b => eligible(a, b)));
  let nodes = 0, limit = false;
  function constrainOccupancy(todo, options, used, usedTwice) {
    const needTwice = double & ~used;
    const needOnce = ((once | double) & ~usedTwice) & ~(once & used);
    let reduced = true;
    while (reduced) {
      const unions = todo.map(p => options[p].reduce((bits, candidate) => bits | candidate, 0n));
      let some = 0n, two = 0n, three = 0n;
      for (const mask of unions) {
        three |= two & mask;
        two |= some & mask;
        some |= mask;
      }
      if ((needOnce & ~some) || (needTwice & ~two)) return false;
      const forcedSlots = (needOnce & ~two) | (needTwice & ~three);
      reduced = false;
      for (const [i, p] of todo.entries()) {
        const forced = forcedSlots & unions[i];
        if (!forced) continue;
        const remaining = options[p].filter(mask => (mask & forced) === forced);
        if (!remaining.length) return false;
        if (remaining.length !== options[p].length) {
          options[p] = remaining;
          reduced = true;
        }
      }
    }
    return true;
  }

  function visit(todo, options, used, usedTwice) {
    if (++nodes > maxNodes) {
      limit = true;
      return false;
    }
    if (!todo.length) return true;
    if (!constrainOccupancy(todo, options, used, usedTwice)) return false;
    const p = todo.reduce((a, b) => options[b].length < options[a].length ? b : a);
    const rest = todo.filter(q => p !== q);
    for (const mask of options[p]) {
      if (mask & ((used & once) | usedTwice)) continue;
      const there = options.slice();
      const over = (used & mask & double) | usedTwice;
      const usedNext = used | mask;
      const full = over | (usedNext & once);
      let viable = true;
      for (const q of rest) {
        there[q] = options[q].filter(candidate => {
          if (candidate & full) return false;
          const same = candidate & mask;
          return edges[p][q] ? same !== 0n && (same & (same - 1n)) === 0n : same === 0n;
        });
        if (!there[q].length) {
          viable = false;
          break;
        }
      }
      if (!viable) continue;
      solution[p] = mask;
      if (visit(rest, there, usedNext, over)) return true;
      if (limit) return false;
    }
    return false;
  }
  const sat = visit(queue, domains, 0n, 0n);
  return { status: sat ? 'sat' : limit ? 'unknown' : 'unsat', nodes, solution: sat ? solution : undefined };
}

const [name, a, b, source, seedPath, output, budget] = process.argv.slice(2);
assert(['abelian', 'dihedral'].includes(name));
const [firstCell, secondCell] = [Number(a), Number(b)];
const { rounds } = JSON.parse(readFileSync(source, 'utf8'));
const A = fiber(name, firstCell), B = fiber(name, secondCell);
const layout = remapSeed(JSON.parse(readFileSync(seedPath, 'utf8')), firstCell, A);
verifySeed(rounds, firstCell, A, layout);
const domains = domainData(rounds, A, B, layout, secondCell);
const start = Date.now();
const { status, nodes, solution } = place(rounds, secondCell, B, domains, Number(budget));
const result = {
  group: name, selected: [firstCell, secondCell], status, nodes,
  options: domains.map(domain => domain.length),
  elapsedMs: Date.now() - start,
};
if (solution) {
  const placed = rounds.map((round, k) => round.map((_, l) =>
    solution.flatMap((mask, p) => mask & bit(12 * k + l) ? [p] : [])));
  result.checkedPairs = [...A, ...B].flatMap((p, i, pts) =>
    pts.slice(i + 1).filter(q => eligible(p, q))).length;
  result.placements = [layout, placed];
}
writeFileSync(output, JSON.stringify(result) + '\n');
const { placements, ...small } = result;
console.log(JSON.stringify(small));
