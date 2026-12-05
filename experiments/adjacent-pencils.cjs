'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const {groupTable} = require('./group12-transversals.cjs');
const {checkAffineClasses} = require('./triangle-sat.cjs');
const range = n => Array.from({length: n}, (_, i) => i);
const makeAdditive = q => range(q).map(r => range(q).map(c => (r + c) % q));

function formula(q, pencilCount, square, emit = {}) {
  assert(Number.isInteger(q) && q >= 3 && pencilCount > 0 && pencilCount <= q);
  const ranks = range(q);
  const colors = range(q - 2);
  const anchors = range(pencilCount);
  const cells = ranks.flatMap(r => ranks.map(c => [r, c]));
  const families = {latin: 0, pencil: 0, colors: 0, intersections: 0, symmetry: 0};
  let variables = 0;
  function variable(kind, ...coords) {
    const id = ++variables;
    emit.variable?.(id, kind, coords);
    return id;
  }
  function clause(kind, literals) {
    families[kind]++;
    emit.clause?.(literals);
  }
  function atMostOne(kind, literals) {
    for (const [i, a] of literals.entries()) {
      for (let j = i + 1; j < literals.length; j++) clause(kind, [-a, -literals[j]]);
    }
  }
  function exactlyOne(kind, literals) {
    clause(kind, literals);
    atMostOne(kind, literals);
  }
  const cell = (r, c) => r * q + c;
  const L = square ? null : cells.map((_, p) => ranks.map(s => variable('L', p, s)));
  if (L) {
    for (const values of L) exactlyOne('latin', values);
    for (const a of ranks) {
      for (const s of ranks) {
        exactlyOne('latin', ranks.map(c => L[cell(a, c)][s]));
        exactlyOne('latin', ranks.map(r => L[cell(r, a)][s]));
      }
      clause('symmetry', [L[cell(a, 0)][a]]);
      if (a) clause('symmetry', [L[cell(0, a)][a]]);
    }
  }
  const B = anchors.map(b => cells.map(([r, c], p) =>
    r && c !== b && (!square || square[r][c] !== b) ?
      colors.map(k => variable('B', b, p, k)) : null));

  for (const b of anchors) {
    for (const [p, incidence] of B[b].entries()) if (incidence) {
      exactlyOne('pencil', L ? [...incidence, L[p][b]] : incidence);
    }
    for (const k of colors) {
      for (const a of ranks) {
        if (a) exactlyOne('pencil', ranks.map(c => B[b][cell(a, c)]?.[k]).filter(Boolean));
        if (a !== b) exactlyOne('pencil', ranks.map(r => B[b][cell(r, a)]?.[k]).filter(Boolean));
      }
      for (const s of ranks) if (s !== b) {
        if (square) {
          exactlyOne('pencil', cells.flatMap(([r, c], p) =>
            square[r][c] === s && B[b][p] ? [B[b][p][k]] : []));
        } else {
          const rowsWithSymbol = [];
          for (const r of ranks.slice(1)) {
            const occupied = variable('S', b, k, s, r);
            rowsWithSymbol.push(occupied);
            for (const c of ranks) {
              const p = cell(r, c);
              if (B[b][p]) clause('pencil', [-B[b][p][k], -L[p][s], occupied]);
            }
          }
          exactlyOne('pencil', rowsWithSymbol);
        }
      }
    }
  }
  for (const p of cells.keys()) for (const k of colors) {
    atMostOne('colors', anchors.map(b => B[b][p]?.[k]).filter(Boolean));
  }

  for (const b of anchors) for (const other of anchors.slice(b + 1)) {
    for (const k of colors) for (const j of colors) if (k !== j) {
      const rowsWithIntersection = [];
      for (const r of ranks.slice(1)) {
        const candidates = ranks.map(c => cell(r, c)).filter(p => B[b][p] && B[other][p]);
        if (!candidates.length) continue;
        const meet = variable('I', b, other, k, j, r);
        rowsWithIntersection.push(meet);
        for (const p of candidates) {
          clause('intersections', [-B[b][p][k], -B[other][p][j], meet]);
        }
      }
      exactlyOne('intersections', rowsWithIntersection);
    }
  }
  if (square) {
    const originLine = ranks.map(c => B[0][cell(1, c)]).filter(Boolean);
    assert.equal(originLine.length, colors.length);
    for (const k of colors) clause('symmetry', [originLine[k][k]]);
  }
  return {q, pencilCount, variables, clauses: Object.values(families).reduce((a,b) => a+b, 0),
    families};
}

function checkPencils(q, pencils, square) {
  const ranks = range(q);
  const cells = ranks.flatMap(r => ranks.map(c => [r, c]));
  const fixed = [
    ranks.map(r => ranks.map(c => q * r + c)),
    ranks.map(c => ranks.map(r => q * r + c)),
    ranks.map(s => cells.flatMap(([r, c], p) => square[r][c] === s ? [p] : [])),
  ];
  checkAffineClasses(q, fixed);
  const foundPairs = new Set();
  for (const line of [...fixed.flat(), ...pencils.flat()]) {
    assert.equal(line.length, q);
    assert.equal(new Set(line).size, q);
    for (const [i, a] of line.entries()) {
      assert(Number.isInteger(a) && a >= 0 && a < q ** 2);
      for (const b of line.slice(i + 1)) {
        const id = Math.min(a, b) * q ** 2 + Math.max(a, b);
        assert(!foundPairs.has(id));
        foundPairs.add(id);
      }
    }
  }
  if (pencils.length === q) {
    const complete = [...fixed, ...range(q - 2).map(k => pencils.map(p => p[k]))];
    const covered = checkAffineClasses(q, complete);
    assert(covered.every(x => x.size === q ** 2 - 1));
  }
}

function write(q, pencils, square, path) {
  const result = formula(q, pencils, square);
  const fd = fs.openSync(path, 'w');
  try {
    fs.writeSync(fd, 'p cnf ' + result.variables + ' ' + result.clauses + '\n');
    let columns = [];
    formula(q, pencils, square, {clause(lits) {
      columns.push(lits.join(' ') + ' 0\n');
      if (columns.length === 2048) {
        fs.writeSync(fd, columns.join(''));
        columns = [];
      }
    }});
    if (columns.length) fs.writeSync(fd, columns.join(''));
  } finally {
    fs.closeSync(fd);
  }
  return result;
}

function verify(q, pencils, square, path) {
  const ids = new Set(fs.readFileSync(path, 'utf8').split(/\r?\n/).filter(line => line.startsWith('v '))
    .flatMap(line => line.slice(2).trim().split(/\s+/).map(Number)));
  const directions = range(pencils).map(b => range(q - 2).map(() => [b]));
  const table = square || range(q).map(() => Array(q));
  const info = formula(q, pencils, square, {
    variable(id, kind, [a,b,c]) {
      if (!ids.has(id)) return;
      if (kind === 'L') table[Math.floor(a / q)][a % q] = b;
      if (kind === 'B') directions[a][c].push(b);
    },
    clause(lits) { assert(lits.some(lit => ids.has(lit))); },
  });
  checkPencils(q, directions, table);
  return info;
}

function fieldControl(q, pencils, fixSquare) {
  const table = makeAdditive(q);
  const slopes = range(q).slice(1, q - 1);
  const mod = (a, n) => (a % n + n) % n;
  const directions = range(pencils).map(b => slopes.map(m =>
    range(q).map(r => r * q + (b + m*r)%q)));
  checkPencils(q, directions, table);
  const assigned = [false];
  return formula(q, pencils, fixSquare ? table : null, {
    variable(id, kind, [a,b,c,d,e]) {
      switch (kind) {
        case 'L': assigned[id] = table[Math.floor(a/q)][a%q] === b; break;
        case 'B': assigned[id] = directions[a][c].includes(b); break;
        case 'S': {
          const p = directions[a][b][d];
          assigned[id] = table[d][p%q] === c;
          break;
        }
        case 'I': assigned[id] = directions[a][c][e] === directions[b][d][e]; break;
        default: throw new Error('Unknown kind ' + kind);
      }
    },
    clause(lits) { assert(lits.some(lit => assigned[Math.abs(lit)] === (lit>0))); },
  });
}

if (require.main === module) {
  const [command, order, count, group, path] = process.argv.slice(2);
  const q = Number(order);
  const pencils = Number(count);
  if (command === 'control') console.log(fieldControl(q, pencils, group === 'additive'));
  else {
    const square = group === 'free' ? null : group === 'additive' ? makeAdditive(q) : groupTable(group);
    if (command === 'write') console.log(write(q, pencils, square, path));
    else if (command === 'verify') console.log(verify(q, pencils, square, path));
    else throw new Error('Unknown command');
  }
}
module.exports = {formula, verify};

