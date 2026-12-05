'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const {createInterface} = require('node:readline');

function dimacsLines(path) {
  return createInterface({input: fs.createReadStream(path), crlfDelay: Infinity});
}

function attachClauses(variables) {
  const watches = Array.from({length: 2 * variables + 2}, () => []);
  const signs = new Int8Array(variables + 1);
  const units = [];
  const litIndex = lit => 2 * Math.abs(lit) + Number(lit < 0);
  const signedValue = lit => signs[Math.abs(lit)] * Math.sign(lit);
  let empty = false;

  function add(source) {
    const clause = [...new Set(source)];
    if (!clause.length) empty = true;
    else if (clause.length === 1) units.push(clause[0]);
    else {
      watches[litIndex(clause[0])].push(clause);
      watches[litIndex(clause[1])].push(clause);
    }
  }

  function rup(clause) {
    if (empty) return true;
    const queue = [];
    function enqueue(lit) {
      const old = signedValue(lit);
      if (old < 0) return false;
      if (old === 0) {
        signs[Math.abs(lit)] = Math.sign(lit);
        queue.push(lit);
      }
      return true;
    }
    function propagate() {
      for (const lit of units) if (!enqueue(lit)) return true;
      for (const lit of clause) if (!enqueue(-lit)) return true;

      for (let read = 0; read < queue.length; read++) {
        const falsified = -queue[read];
        const active = watches[litIndex(falsified)];
        for (let i = 0; i < active.length;) {
          const watched = active[i];
          if (watched[0] !== falsified) [watched[0], watched[1]] = [watched[1], watched[0]];
          const other = watched[1];
          if (signedValue(other) > 0) {
            i++;
            continue;
          }
          let next = 2;
          while (next < watched.length && signedValue(watched[next]) < 0) next++;
          if (next < watched.length) {
            [watched[0], watched[next]] = [watched[next], watched[0]];
            active[i] = active[active.length - 1];
            active.pop();
            watches[litIndex(watched[0])].push(watched);
          } else {
            if (!enqueue(other)) return true;
            i++;
          }
        }
      }
      return false;
    }

    try {
      return propagate();
    } finally {
      for (const lit of queue) signs[Math.abs(lit)] = 0;
    }
  }

  return {add, rup};
}

function tokens(text, variables) {
  const items = text.trim().split(/\s+/);
  assert(items.every(item => /^-?\d+$/.test(item)), 'invalid DIMACS token');
  const literals = items.map(Number);
  assert(literals.every(lit => Number.isSafeInteger(lit) && Math.abs(lit) <= variables),
    'literal outside the declared variable range');
  return literals;
}

async function check(cnfPath, proofPath) {
  let declared, variables, store;
  let clause = [];
  let clauses = 0;
  for await (const raw of dimacsLines(cnfPath)) {
    const line = raw.trim();
    if (!line || line.startsWith('c')) continue;
    if (!store) {
      const header = /^p\s+cnf\s+(\d+)\s+(\d+)$/.exec(line);
      assert(header, 'missing DIMACS header');
      variables = Number(header[1]);
      declared = Number(header[2]);
      store = attachClauses(variables);
      continue;
    }
    for (const lit of tokens(line, variables)) {
      if (lit) clause.push(lit);
      else {
        store.add(clause);
        clause = [];
        clauses++;
      }
    }
  }
  assert(store && clauses === declared && !clause.length, 'invalid input clause count');

  let additions = 0;
  let deletions = 0;
  for await (const raw of dimacsLines(proofPath)) {
    const line = raw.trim();
    if (!line || line.startsWith('c')) continue;
    const deletion = /^d\s/.test(line);
    const step = tokens(deletion ? line.slice(1) : line, variables);
    assert.equal(step.pop(), 0, 'proof step must end in zero');
    assert(!step.includes(0), 'only one clause per proof step is supported');
    if (deletion) {
      // Keeping proved clauses can only help subsequent unit propagation.
      deletions++;
      continue;
    }
    additions++;
    assert(store.rup(step), 'proof addition ' + additions + ' is not RUP');
    if (!step.length) return {variables, clauses, additions, deletions};
    store.add(step);
  }
  throw new Error('the proof never derives the empty clause');
}

if (require.main === module) {
  const [, , cnf, proof] = process.argv;
  assert(cnf && proof, 'usage: node verify-rup.cjs FILE.cnf FILE.proof');
  check(cnf, proof).then(result => console.log(JSON.stringify(result))).catch(error => {
    console.error(error.message);
    process.exitCode = 1;
  });
}

module.exports = {check};
