'use strict';

const fs = require('node:fs');
const {init} = require('z3-solver');

async function run(path, timeout, outputPath) {
  const {Context, Z3, em} = await init();
  const context = new Context('triangle');
  const solver = new context.Solver('QF_FD');
  solver.set('timeout', timeout);
  const text = fs.readFileSync(path);
  const header = /^p cnf (\d+) (\d+)/.exec(text.subarray(0, 100).toString());
  if (!header) throw new Error('Missing DIMACS header');

  const started = Date.now();
  em.FS.writeFile('/triangle.cnf', text);
  Z3.solver_from_file(context.ptr, solver.ptr, '/triangle.cnf');
  console.log(JSON.stringify({phase: 'parsed', variables: Number(header[1]),
    clauses: Number(header[2]), ms: Date.now() - started}));

  const beginSolve = Date.now();
  const status = await solver.check();
  console.log(JSON.stringify({phase: 'solved', status, ms: Date.now() - beginSolve,
    reason: status === 'unknown' ? Z3.solver_get_reason_unknown(context.ptr, solver.ptr) : undefined}));
  if (status !== 'sat') return;
  const model = solver.model();
  const literals = [];
  for (const declaration of model.decls()) {
    const [_, id] = /^(?:k!)?(\d+)$/.exec(String(declaration.name())) || [];
    if (id === undefined) throw new Error('Unexpected DIMACS Boolean name ' + declaration.name());
    const value = String(model.get(declaration));
    if (value !== 'false' && value !== 'true') throw new Error('Non-Boolean value ' + value);
    literals.push(value === 'true' ? id : '-' + id);
  }
  fs.writeFileSync(outputPath, 's SATISFIABLE\nv ' + literals.join(' ') + ' 0\n');
}

const [path, timeout, outputPath] = process.argv.slice(2);
run(path, Number(timeout), outputPath).then(() => process.exit(0), error => {
  console.error(error);
  process.exit(1);
});



