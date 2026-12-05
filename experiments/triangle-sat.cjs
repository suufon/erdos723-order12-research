'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const {constrainFailure} = require('./non-desargues-constraints.cjs');

function* partitions(n, min = 2) {
  if (n === 0) yield [];
  for (let k = min; k <= n; k++) {
    for (const tail of partitions(n - k, k)) yield [k, ...tail];
  }
}

function firstRowCases(n) {
  const cases = [];
  for (let markedCycle = 1; markedCycle <= n; markedCycle++) {
    for (const parts of partitions(n - markedCycle)) {
      const permutation = [];
      let first = 0;
      for (const length of [markedCycle, ...parts]) {
        for (let i = 0; i < length; i++) {
          permutation.push(first + (i + 1) % length);
        }
        first += length;
      }
      cases.push({markedCycle, parts, permutation});
    }
  }
  return cases;
}

function rowCaseName({markedCycle, parts}) {
  return [markedCycle, ...parts].join('-');
}

function selectedRowCases(n, {longestRow, rowCase}) {
  const cases = firstRowCases(n).filter(({markedCycle, parts}) =>
    !longestRow || (markedCycle >= 2 && parts.every(k => k <= markedCycle + 1)));
  if (rowCase === undefined) return cases;
  const selected = cases.find(item => rowCaseName(item) === rowCase);
  assert(selected, 'no row cycle type matches the requested options');
  return [selected];
}

function checkFirstRowCases(n, options) {
  const factorial = k => k < 2 ? 1 : k * factorial(k - 1);
  const derangements = k => k < 2 ? 1 - k :
    (k - 1) * (derangements(k - 1) + derangements(k - 2));
  const orbitSizes = [0, 0];
  const classes = [0, 0];
  for (const {markedCycle, parts} of firstRowCases(n)) {
    const multiplicities = new Map();
    for (const k of parts) multiplicities.set(k, (multiplicities.get(k) || 0) + 1);
    let stabilizer = 1;
    for (const [k, m] of multiplicities) stabilizer *= k ** m * factorial(m);
    const movesZero = Number(markedCycle > 1);
    classes[movesZero]++;
    orbitSizes[movesZero] += factorial(n - 1) / stabilizer;
  }
  assert.deepEqual(orbitSizes, [derangements(n - 1), derangements(n)]);
  const projectedTypes = [...partitions(n + 1)]
    .filter(parts => parts.at(-1) >= 3)
    .map(parts => [parts.at(-1) - 1, ...parts.slice(0, -1)].join('-'));
  const longestCases = selectedRowCases(n, {longestRow: true}).map(rowCaseName);
  assert.deepEqual([...longestCases].sort(), projectedTypes.sort());
  return {n, classes, orbitSizes, longestCases,
    selected: options.rowCase !== undefined ? selectedRowCases(n, options).map(rowCaseName) : undefined};
}

function selectMobile(n, removed = 0, rectangle = false, rowDeficits) {
  const size = n * n;
  assert(Number.isInteger(removed) && 0 <= removed && removed < size);
  let shape = null;
  if (rowDeficits) {
    assert(!rectangle, 'choose either explicit row deficits or a rectangle');
    assert(rowDeficits.length < n);
    assert(rowDeficits.every(d => Number.isInteger(d) && d >= 1 && d <= n));
    assert.equal(rowDeficits.reduce((sum, d) => sum + d, 0), removed);
  }
  if (rectangle) {
    for (let rows = 1; rows <= n && rows * rows <= removed; rows++) {
      const cols = removed / rows;
      if (Number.isInteger(cols) && cols <= n) shape = [rows, cols];
    }
    assert(shape, 'the number removed must factor into two positive sides at most n');
  }
  const ids = [];
  const index = Array(size).fill(-1);
  for (let p = 0; p < size; p++) {
    const row = Math.floor(p / n);
    const column = p % n;
    const deleted = rowDeficits
      ? column >= n - (rowDeficits[row - (n - rowDeficits.length)] ?? 0)
      : shape ? row >= n - shape[0] && column >= n - shape[1] : p >= size - removed;
    if (deleted) continue;
    index[p] = ids.length;
    ids.push(p);
  }
  return {ids, index, shape};
}

function triangleFormula(n, emit, options) {
  const {bothSquares, canonicalRow, longestRow, rowCase, removed = 0, exactPairs, rectangle, rowDeficits,
    nonDesargues, centerCase, pencilLex} = options;
  assert(!pencilLex || nonDesargues, 'pencil-lex requires a Desargues-failure anchor');
  assert(!centerCase || nonDesargues, 'a center type requires non-desargues');
  assert(!nonDesargues || (!canonicalRow && !longestRow && !rowCase),
    'the Desargues-failure anchor has a separate choice of triangle and reference line');
  assert(Number.isInteger(n) && n >= 2);
  const labels = Array.from({length: n}, (_, i) => i);
  const cells = labels.flatMap(r => labels.map(c => [r, c]));
  const size = cells.length;
  const selection = selectMobile(n, removed, rectangle, rowDeficits);
  const mobile = selection.ids.map(p => cells[p]);
  const kept = mobile.length;
  assert(!removed || bothSquares);
  let pointExactGroups = 0;
  let variables = 0;
  const clauses = {latin: 0, grid: 0, symbol: 0, intersection: 0, symmetry: 0};
  if (nonDesargues) clauses.desargues = 0;
  if (pencilLex) clauses.pencilOrder = 0;
  const variable = (kind, ...coordinates) => {
    const id = ++variables;
    emit.variable?.(id, kind, coordinates);
    return id;
  };
  const clause = (family, literals) => {
    clauses[family]++;
    emit.clause?.(literals);
  };
  function atMostOne(family, literals) {
    for (let i = 0; i < literals.length; i++) {
      for (let j = i + 1; j < literals.length; j++) {
        clause(family, [-literals[i], -literals[j]]);
      }
    }
  }
  function exactlyOne(family, literals) {
    clause(family, literals);
    atMostOne(family, literals);
  }

  const L = cells.map((_, p) => labels.map(k => variable('L', p, k)));
  const M = bothSquares ? mobile.map((_, q) => labels.map(k => variable('M', q, k))) : null;
  const B = cells.map(([r, c], p) => mobile.map(([u, v], q) =>
    r === u || c === v ? 0 : variable('B', p, q)));
  const cell = (r, c) => r * n + c;

  for (const square of M ? [L, M] : [L]) {
    for (const choices of square) exactlyOne('latin', choices);
    for (const i of labels) {
      for (const k of labels) {
        for (const group of [labels.map(j => cell(i, j)), labels.map(j => cell(j, i))]) {
          const positions = square === M ? group.map(p => selection.index[p]) : group;
          const choices = positions.filter(p => p >= 0).map(p => square[p][k]);
          if (choices.length === n) exactlyOne('latin', choices);
          else atMostOne('latin', choices);
        }
      }
    }
  }

  for (let q = 0; q < kept; q++) {
    const [u, v] = mobile[q];
    for (const i of labels) {
      if (i !== u) {
        exactlyOne('grid', labels.filter(j => j !== v).map(j => B[cell(i, j)][q]));
      }
      if (i !== v) {
        exactlyOne('grid', labels.filter(j => j !== u).map(j => B[cell(j, i)][q]));
      }
    }
  }
  function constrainPointGroup(p, positions) {
    const choices = positions.map(k => selection.index[k])
      .filter(q => q >= 0).map(q => B[p][q]);
    if (choices.length === n - 1) {
      pointExactGroups++;
      exactlyOne('grid', choices);
    } else {
      atMostOne('grid', choices);
    }
  }
  for (let p = 0; p < size; p++) {
    const [r, c] = cells[p];
    for (const i of labels) {
      if (i !== r) constrainPointGroup(p, labels.filter(j => j !== c).map(j => cell(i, j)));
      if (i !== c) constrainPointGroup(p, labels.filter(j => j !== r).map(j => cell(j, i)));
    }
  }

  for (let q = 0; q < kept; q++) {
    const [u, v] = mobile[q];
    for (const k of labels) {
      const occupied = M ? [M[q][k]] : [];
      for (const r of labels) {
        if (r === u) continue;
        const containsSymbol = variable('X', q, r, k);
        occupied.push(containsSymbol);
        for (const c of labels) {
          if (c === v) continue;
          const p = cell(r, c);
          clause('symbol', [-B[p][q], -L[p][k], containsSymbol]);
        }
      }
      atMostOne('symbol', occupied);
    }
  }

  for (let q = 0; q < kept; q++) {
    const [u, v] = mobile[q];
    for (let other = q + 1; other < kept; other++) {
      const [otherU, otherV] = mobile[other];
      if (u === otherU || v === otherV) continue;
      const intersections = [];
      if (M) {
        const equalSymbol = variable('E', q, other);
        intersections.push(equalSymbol);
        for (const k of labels) {
          clause('intersection', [-M[q][k], -M[other][k], equalSymbol]);
          if (exactPairs) clause('intersection', [-equalSymbol, -M[q][k], M[other][k]]);
        }
      }
      for (const r of labels) {
        if (r === u || r === otherU) continue;
        const meetInRow = variable('I', q, other, r);
        intersections.push(meetInRow);
        for (const c of labels) {
          if (c === v) continue;
          const p = cell(r, c);
          if (c !== otherV) clause('intersection', [-B[p][q], -B[p][other], meetInRow]);
          if (exactPairs) {
            const reverse = [-meetInRow, -B[p][q]];
            if (c !== otherV) reverse.push(B[p][other]);
            clause('intersection', reverse);
          }
        }
      }
      if (exactPairs) exactlyOne('intersection', intersections);
      else atMostOne('intersection', intersections);
    }
  }

  // Reindex the missing coordinates and each coordinate of one mobile line.
  if (M) clause('symmetry', [M[0][0]]);
  for (const i of labels.slice(1)) {
    clause('symmetry', [B[cell(i, i)][0]]);
    clause('symmetry', [L[cell(i, i)][i]]);
  }
  const desarguesCenters = nonDesargues
    ? constrainFailure({n, mobile, L, M, B, variable, clause, exactlyOne, centerCase, pencilLex}) : undefined;
  let rowCases;
  if (canonicalRow || longestRow || rowCase !== undefined) {
    const cases = selectedRowCases(n, options);
    assert(cases.length > 0, 'no row cycle type matches the requested options');
    rowCases = cases.map(rowCaseName);
    if (cases.length === 1) {
      for (const i of labels) clause('symmetry', [L[i][cases[0].permutation[i]]]);
    } else {
      const choices = [];
      for (const {permutation} of cases) {
        const selected = variable('C', ...permutation);
        choices.push(selected);
        for (const i of labels) clause('symmetry', [-selected, L[i][permutation[i]]]);
      }
      clause('symmetry', choices);
    }
  }

  return {n, kept, rectangle: selection.shape, rowDeficits, pointExactGroups, rowCases, desarguesCenters,
    variables, clauses,
    total: Object.values(clauses).reduce((a, b) => a + b, 0)};
}

function projectiveCoordinates(q) {
  const vectors = [];
  for (let lead = 0; lead < 3; lead++) {
    for (let tail = 0; tail < q ** (2 - lead); tail++) {
      vectors.push(Array.from({length: 3}, (_, i) =>
        i < lead ? 0 : i === lead ? 1 : Math.floor(tail / q ** (2 - i)) % q));
    }
  }
  return vectors;
}

function fieldTriangle(q) {
  const n = q - 1;
  const vectors = projectiveCoordinates(q);
  const incident = (p, l) => p.reduce((sum, x, i) => sum + x * l[i], 0) % q === 0;
  const interior = vectors.filter(p => p.every(x => x !== 0));
  const mobile = vectors.filter(l => l.every(x => x !== 0));
  const pencils = Array.from({length: 3}, (_, dim) =>
    vectors.filter(l => l[dim] === 0 && l.filter(x => x !== 0).length === 2));
  const pts = interior.map(p => pencils.map(pencil => pencil.findIndex(l => incident(p, l))));
  const misses = mobile.map(l => pencils.map((pencil, dim) => {
    const exterior = vectors.find(p => p[dim] === 0 &&
      p.filter(x => x !== 0).length === 2 && incident(p, l));
    return pencil.findIndex(a => incident(exterior, a));
  }));
  const permutations = [0, 1, 2].map(d => {
    const indices = [misses[0][d], ...pts.filter((_, i) => incident(interior[i], mobile[0]))
      .map(p => p[d])];
    assert.equal(new Set(indices).size, n);
    return indices.map((_, k) => indices.indexOf(k));
  });
  const relabel = data => data.map((k, d) => permutations[d][k]);
  const L = Array(n * n);
  const M = Array(n * n);
  const B = Array.from({length: n * n}, () => Array(n * n).fill(false));
  for (let p = 0; p < interior.length; p++) {
    const [r, c, k] = relabel(pts[p]);
    L[r * n + c] = k;
    for (let l = 0; l < mobile.length; l++) {
      const [u, v, s] = relabel(misses[l]);
      M[u * n + v] = s;
      B[r * n + c][u * n + v] = incident(interior[p], mobile[l]);
    }
  }
  return {L, M, B};
}

function projectiveLines(n, {L, M, B}, mobileIds) {
  const labels = Array.from({length: n}, (_, i) => i);
  const size = n * n;
  const vertices = Array.from({length: 3}, (_, d) => size + 3 * n + d);
  const exterior = (d, t) => size + n * d + t;
  const coords = p => [Math.floor(p / n), p % n, L[p]];
  const points = Array.from({length: size}, (_, p) => p);
  const lines = (mobileIds ?? points).map((p, q) => [
    ...points.filter(r => B[r][q]),
    exterior(0, Math.floor(p / n)), exterior(1, p % n), exterior(2, M[q]),
  ]);
  for (let d = 0; d < 3; d++) {
    lines.push([...vertices.filter((_, i) => i !== d), ...labels.map(t => exterior(d, t))]);
    for (const k of labels) {
      lines.push([vertices[d], exterior(d, k), ...points.filter(p => coords(p)[d] === k)]);
    }
  }
  return lines;
}

function verifyConfiguration(n, chart, mobileIds) {
  const lines = projectiveLines(n, chart, mobileIds);
  const size = n * n;
  const count = size + 3 * n + 3;
  assert.equal(lines.length, (mobileIds?.length ?? size) + 3 * (n + 1));
  const degrees = Array(count).fill(0);
  const joins = new Uint8Array(count * count);
  for (const line of lines) {
    assert.equal(line.length, n + 2);
    assert.equal(new Set(line).size, n + 2);
    for (const point of line) {
      assert(Number.isInteger(point) && 0 <= point && point < count);
      degrees[point]++;
    }
    for (let i = 0; i < line.length; i++) {
      for (let j = i + 1; j < line.length; j++) {
        const a = Math.min(line[i], line[j]);
        const b = Math.max(line[i], line[j]);
        assert(Number.isInteger(a) && Number.isInteger(b) && a >= 0 && b < count);
        const index = a * count + b;
        assert.equal(joins[index], 0, 'a pair lies on two lines');
        joins[index] = 1;
      }
    }
  }
  const chooseTwo = k => k * (k - 1) / 2;
  const intersectingPairs = degrees.reduce((sum, degree) => sum + chooseTwo(degree), 0);
  assert.equal(intersectingPairs, chooseTwo(lines.length), 'two lines are disjoint');
  return {lines: lines.length, maxDeficit: n + 2 - Math.min(...degrees)};
}

function checkAffineClasses(order, classes) {
  const size = order ** 2;
  const covered = Array.from({length: size}, () => new Set());
  for (const parallel of classes) {
    assert.equal(parallel.length, order);
    const used = new Set();
    for (const line of parallel) {
      assert.equal(line.length, order);
      for (const point of line) {
        assert(Number.isInteger(point) && 0 <= point && point < size);
        assert(!used.has(point));
        used.add(point);
        for (const other of line) if (other !== point) {
          assert(!covered[point].has(other));
          covered[point].add(other);
        }
      }
    }
    assert.equal(used.size, size);
  }
  return covered;
}

function completeDeficiencyTwo(order, classes) {
  assert(order >= 5 && classes.length === order - 1);
  const covered = checkAffineClasses(order, classes);
  const points = covered.map((_, p) => p);
  const neighbors = covered.map((used, p) => new Set(points.filter(q => q !== p && !used.has(q))));
  const cliques = new Map();
  for (const p of points) {
    const local = neighbors[p];
    assert.equal(local.size, 2 * (order - 1));
    for (let q = p + 1; q < points.length; q++) {
      const common = [...local].filter(r => neighbors[q].has(r)).length;
      assert.equal(common, local.has(q) ? order - 2 : 2);
    }
    const first = local.values().next().value;
    const left = [...local].filter(q => q === first || neighbors[first].has(q));
    const right = [...local].filter(q => q !== first && !neighbors[first].has(q));
    for (const group of [left, right]) {
      assert.equal(group.length, order - 1);
      assert(group.every(q => group.every(r => q === r || neighbors[q].has(r))));
      const clique = [p, ...group].sort((a, b) => a - b);
      cliques.set(clique.join(','), clique);
    }
  }
  const lines = [...cliques.values()];
  assert.equal(lines.length, 2 * order);
  const seed = new Set(lines[0]);
  const right = lines.slice(1).filter(line => line.some(p => seed.has(p)));
  const rightSet = new Set(right);
  const left = lines.filter(line => !rightSet.has(line));
  const completed = [...classes, left, right];
  assert(checkAffineClasses(order, completed).every(s => s.size === points.length - 1));
  return completed;
}

function triangleNet(n, chart, omittedGroups) {
  const {L, M, B} = chart;
  const size = n ** 2;
  const points = L.map((_, p) => p);
  const labels = Array.from({length: n}, (_, k) => k);
  const bExterior = k => size + k;
  const cExterior = k => size + n + k;
  const A = size + 2 * n;
  const classes = [
    [[A, ...labels.map(cExterior)], ...labels.map(k =>
      [bExterior(k), ...points.filter(p => p % n === k)])],
    [[A, ...labels.map(bExterior)], ...labels.map(k =>
      [cExterior(k), ...points.filter(p => L[p] === k)])],
  ];
  for (let u = 0; u < n - omittedGroups; u++) {
    const parallel = [[A, ...points.filter(p => Math.floor(p / n) === u)]];
    for (let v = 0; v < n; v++) {
      const q = u * n + v;
      parallel.push([bExterior(v), cExterior(M[q]), ...points.filter(p => B[p][q])]);
    }
    classes.push(parallel);
  }
  return classes;
}

function completeTriangleNet(n, chart) {
  return completeDeficiencyTwo(n + 1, triangleNet(n, chart, 2)).map(group => group.length);
}

function fieldControl(q, options) {
  return checkTriangleWitness(q, fieldTriangle(q), options);
}

function checkTriangleWitness(q, chart, options, seedValue) {
  const n = q - 1;
  verifyConfiguration(n, chart);
  const {L, M, B} = chart;
  const {ids} = selectMobile(n, options.removed, options.rectangle, options.rowDeficits);
  const checked = verifyConfiguration(n, {
    L, M: ids.map(p => M[p]), B: B.map(row => ids.map(p => row[p])),
  }, ids);
  const assignment = [false];
  const stats = triangleFormula(n, {
    variable(id, kind, coordinates) {
      const [a, b, c] = coordinates;
      let value;
      switch (kind) {
        case 'L': value = L[a] === b; break;
        case 'C': value = coordinates.every((k, i) => L[i] === k); break;
        case 'M': value = M[ids[a]] === b; break;
        case 'B': value = B[a][ids[b]]; break;
        case 'E': value = M[ids[a]] === M[ids[b]]; break;
        case 'X':
          value = B.slice(b * n, (b + 1) * n).some((row, j) =>
            row[ids[a]] && L[b * n + j] === c);
          break;
        case 'I':
          value = B.slice(c * n, (c + 1) * n).some(row => row[ids[a]] && row[ids[b]]);
          break;
        default:
          assert(seedValue && kind.startsWith('D'), 'Unrecognized variable kind ' + kind);
          value = seedValue(kind, coordinates);
      }
      assignment[id] = value;
    },
    clause(literals) {
      assert(literals.some(lit => assignment[Math.abs(lit)] === (lit > 0)),
        'field witness violates clause ' + literals.join(' '));
    },
  }, options);
  return {...stats, checked};
}

function writeDimacs(n, path, options) {
  const stats = triangleFormula(n, {}, options);
  const fd = fs.openSync(path, 'w');
  try {
    fs.writeSync(fd, ['p', 'cnf', stats.variables, stats.total].join(' ') + '\n');
    let lines = [];
    triangleFormula(n, {clause(literals) {
      lines.push(literals.join(' ') + ' 0\n');
      if (lines.length >= 2048) {
        fs.writeSync(fd, lines.join(''));
        lines = [];
      }
    }}, options);
    if (lines.length) fs.writeSync(fd, lines.join(''));
  } finally {
    fs.closeSync(fd);
  }
  return stats;
}

function verifyDimacsAssignment(n, path, options, inspectChart) {
  const source = fs.readFileSync(path, 'utf8');
  const rows = source.split(/\r?\n/).filter(line => /^v /.test(line));
  assert(rows.length > 0, 'DIMACS solution with v-lines required');
  const assignment = new Map();
  for (const line of rows) {
    for (const item of line.trim().slice(2).split(/\s+/)) {
      const lit = Number(item);
      assert(Number.isInteger(lit));
      if (!lit) continue;
      const id = Math.abs(lit);
      assert(!assignment.has(id) || assignment.get(id) === (lit > 0));
      assignment.set(id, lit > 0);
    }
  }
  const size = n * n;
  const chart = {
    L: Array(size), M: Array(size),
    B: Array.from({length: size}, () => Array(size).fill(false)),
  };
  const stats = triangleFormula(n, {
    variable(id, kind, [a, b]) {
      const value = assignment.get(id);
      if (!value) return;
      if (kind === 'L' || kind === 'M') chart[kind][a] = b;
      if (kind === 'B') chart.B[a][b] = true;
    },
    clause(literals) {
      assert(literals.some(lit => assignment.get(Math.abs(lit)) === (lit > 0)),
        'solver assignment violates clause ' + literals.join(' '));
    },
  }, options);
  if (!options.bothSquares) {
    for (let q = 0; q < size; q++) {
      const seen = new Set(chart.L.filter((_, p) => chart.B[p][q]));
      const missing = Array.from({length: n}, (_, i) => i).filter(i => !seen.has(i));
      assert.equal(missing.length, 1);
      chart.M[q] = missing[0];
    }
  }
  const {ids} = selectMobile(n, options.removed, options.rectangle, options.rowDeficits);
  const checked = verifyConfiguration(n, chart, ids);
  if (options.removed === 2 * n && n >= 4 && !options.rectangle && !options.rowDeficits) {
    console.log({completedNet: completeTriangleNet(n, chart)});
  }
  inspectChart?.(chart);
  return {...stats, checked};
}

if (require.main === module) {
const [command, orderText, path, ...variants] = process.argv.slice(2);
const q = Number(orderText);
const optionNames = [orderText, ...variants];
const partial = optionNames.find(name => /^partial[1-9][0-9]*$/.test(name || ''));
const options = {
  bothSquares: optionNames.includes('dual') || Boolean(partial),
  canonicalRow: optionNames.includes('row'),
  longestRow: optionNames.includes('longest'),
  rowCase: optionNames.find(name => name?.startsWith('rowcase='))?.slice(8),
  removed: partial ? Number(partial.slice(7)) : 0,
  exactPairs: Boolean(partial) && optionNames.includes('exact'),
  rectangle: optionNames.includes('rectangle'),
  rowDeficits: optionNames.find(name => name?.startsWith('omit='))?.slice(5).split('-').map(Number),
  nonDesargues: optionNames.includes('non-desargues'),
  pencilLex: optionNames.includes('pencil-lex'),
  centerCase: optionNames.find(name => name?.startsWith('center='))?.slice(7),
};
if (command === 'dimacs') console.log(writeDimacs(q - 1, path, options));
else if (command === 'verify') console.log(verifyDimacsAssignment(q - 1, path, options));
else if (command === 'stats') console.log(triangleFormula(q - 1, {}, options));
else if (command === 'control') console.log(fieldControl(q, options));
else if (command === 'controls') for (const order of [3, 5, 7, 11]) console.log(fieldControl(order, options));
else if (command === 'row-cases') console.log(checkFirstRowCases(q - 1, options));
else if (command === 'complete') console.log({q, completedNet: completeTriangleNet(q - 1, fieldTriangle(q))});
else throw new Error('Usage: node triangle-sat.cjs controls|control ORDER|stats ORDER|row-cases ORDER|dimacs ORDER FILE|verify ORDER FILE');
}

module.exports = {checkAffineClasses, checkTriangleWitness, fieldTriangle, projectiveLines, selectMobile, triangleNet, verifyDimacsAssignment, writeDimacs};
