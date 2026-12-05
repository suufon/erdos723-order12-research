'use strict';

const assert = require('node:assert/strict');
const {init} = require('z3-solver');
const {groupTable, transversals} = require('./group12-transversals.cjs');
const {formula} = require('./adjacent-pencils.cjs');

const n = 12;
const points = Array.from({length:n*n}, (_,p) => p);
const keys = Array.from({length:n}, (_,p) => p);
const bits = points.map(p => 1n << BigInt(p));
const colors = keys.slice(0, n - 2);
const full = (1 << colors.length) - 1;
const subsets = Array.from({length: full + 1}, (_, i) => i);
const weight = v => v ? 1 + weight(v & (v - 1)) : 0;
subsets.sort((a,b) => weight(a) - weight(b) || a - b);

function normalizeLine(table, line, b) {
  return line.reduce((mask, c, r) => mask | bits[n*r + table[c][b]], 0n);
}

function cutForAnchor(b, lines, pencil) {
  let covered = 0;
  for (const line of lines) {
    let seen = 0;
    let valid = true;
    for (const [i, ray] of pencil.entries()) {
      const meet = line & ray;
      if (!meet) continue;
      if (meet & (meet - 1n)) {
        valid = false;
        break;
      }
      seen |= 1 << i;
    }
    if (valid) {
      assert.equal(weight(seen), colors.length - 1);
      covered |= full ^ seen;
      if (covered === full) return [];
    }
  }

  return colors.filter(k => !(covered & (1 << k))).map(k => {
    const badMasks = new Set();
    let disjoint = 0;
    for (const line of lines) {
      if (line & pencil[k]) continue;
      disjoint++;
      let bad = 0;
      for (const [j, ray] of pencil.entries()) {
        const meet = line & ray;
        if (meet & (meet - 1n)) bad |= 1 << j;
      }
      assert(bad);
      badMasks.add(bad);
    }
    const obstruction = subsets.find(candidate => [...badMasks].every(bad => bad & candidate));
    assert.notEqual(obstruction, undefined);
    assert.equal(obstruction & (1 << k), 0);
    for (const line of lines) if (!(line & pencil[k])) {
      assert(pencil.some((ray, i) => {
        const meet = ray & line;
        return (obstruction & (1 << i)) && (meet & (meet - 1n));
      }));
    }
    return {anchor: b, missingDirection: k, disjoint, blockers: badMasks.size,
      mask: obstruction | (1 << k)};
  }).sort((a,b) => weight(a.mask)-weight(b.mask));
}

async function run(group, limit) {
  const table = groupTable(group);
  const normalized = transversals(table).result;
  const candidates = keys.map(b => normalized.map(line => normalizeLine(table, line, b)));

  const {Context, em, Z3} = await init();
  const ctx = new Context('group_pencil');
  const solver = new ctx.Solver('QF_FD');
  solver.set('timeout', 8000);
  const identifiers = points.map(() => []);
  const lines = [];
  const info = formula(n, 1, table, {
    variable(id, kind, [b,p,k]) {
      assert.equal(kind, 'B');
      assert.equal(b, 0);
      identifiers[p][k] = id;
    },
    clause(lits) { lines.push(lits.join(' ')+' 0'); },
  });
  em.FS.writeFile('/pencil.cnf', 'p cnf '+info.variables+' '+info.clauses+'\n'+lines.join('\n')+'\n');
  Z3.solver_from_file(ctx.ptr, solver.ptr, '/pencil.cnf');
  const atoms = identifiers.map(row => row.map(id => ctx.Bool.const(id)));
  const clausalKeys = new Set();
  const sizes = {};
  let first;
  let last;
  let iterations = 0;
  const start = Date.now();
  while (iterations < limit && Date.now() - start < 60000) {
    const status = await solver.check();
    if (status !== 'sat') {
      console.log(JSON.stringify({group,status,iterations,cuts:clausalKeys.size,sizes,first,last}));
      return;
    }
    iterations++;
    const model = solver.model();
    const pencilIds = colors.map(() => []);
    const pencil = colors.map(() => 0n);
    for (const p of points) {
      if (!identifiers[p].length) continue;
      const trueColors = colors.filter(k => String(model.eval(atoms[p][k],true)) === 'true');
      assert.equal(trueColors.length, 1);
      const [k] = trueColors;
      pencilIds[k].push(identifiers[p][k]);
      pencil[k] |= bits[p];
    }
    pencil.forEach((m,k) => {
      pencil[k] = m | bits[0];
      assert(candidates[0].includes(pencil[k]));
    });
    const obstructionList = [];
    for (const b of keys.slice(1)) {
      obstructionList.push(...cutForAnchor(b,candidates[b],pencil));
      if (obstructionList.length >= 8) break;
    }
    if (!obstructionList.length) {
      console.log(JSON.stringify({group,status:'passes all row-axis point coverage',
        iterations,cuts:clausalKeys.size,sizes,first,last}));
      return;
    }
    const oldCuts = clausalKeys.size;
    obstructionList.sort((a,b) => weight(a.mask)-weight(b.mask));
    for (const obstruction of obstructionList.slice(0,8)) {
      const ids = pencilIds.flatMap((row,k) => obstruction.mask & (1 << k) ? row : [])
        .sort((a,b) => a-b);
      const key = ids.join(',');
      if (clausalKeys.has(key)) continue;
      solver.add(ctx.Or(...ids.map(id => ctx.Bool.const(id).not())));
      clausalKeys.add(key);
      const count = weight(obstruction.mask);
      sizes[count] = (sizes[count] || 0) + 1;
      first ??= obstruction;
      last = obstruction;
    }
    assert(clausalKeys.size > oldCuts);
  }
  console.log(JSON.stringify({group,status:'budget',iterations,cuts:clausalKeys.size,sizes,first,last}));
}
if (require.main === module) {
const [group, limit] = process.argv.slice(2);
run(group, Number(limit)).then(() => process.exit(0), error => {console.error(error);process.exit(1);});
}
module.exports = {cutForAnchor, normalizeLine};

