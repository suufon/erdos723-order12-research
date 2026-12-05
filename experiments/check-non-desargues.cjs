'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const {checkTriangleWitness, selectMobile} = require('./triangle-sat.cjs');
const {centerTypes, centersForRows, placeCenter, pencilLabelGroups} = require('./non-desargues-constraints.cjs');

const range = n => Array.from({length: n}, (_, i) => i);

function readPlane(path, q) {
  const size = q * q + q + 1;
  const incidence = fs.readFileSync(path, 'utf8').trim().split(/\r?\n/)
    .map(line => line.trim().split(/\s+/).map(Number));
  assert.equal(incidence.length, size);
  const lines = range(size).map(() => []);
  const join = range(size).map(() => new Int32Array(size).fill(-1));
  const meet = range(size).map(() => new Int32Array(size).fill(-1));
  for (const [point, through] of incidence.entries()) {
    assert.equal(through.length, q + 1);
    for (const [i, line] of through.entries()) {
      assert(Number.isInteger(line) && line >= 0 && line < size);
      lines[line].push(point);
      for (const other of through.slice(i + 1)) {
        assert.equal(meet[line][other], -1);
        meet[line][other] = meet[other][line] = point;
      }
    }
  }
  for (const [line, points] of lines.entries()) {
    assert.equal(points.length, q + 1);
    for (const [i, a] of points.entries()) for (const b of points.slice(i + 1)) {
      assert.equal(join[a][b], -1);
      join[a][b] = join[b][a] = line;
    }
  }
  return {points: range(size), lines, join, meet};
}

function orientFailure({lines, join, meet}, corners, mates, center) {
  const permutations = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
  for (const order of permutations) {
    const vertices = order.map(i => corners[i]);
    const paired = order.map(i => mates[i]);
    const [a, b, c] = vertices;
    const [aa, bb, cc] = paired;
    const sides = [join[b][c], join[a][c], join[a][b]];
    const mateSides = [join[aa][bb], join[aa][cc], join[bb][cc]];
    const anchor = join[meet[sides[2]][mateSides[0]]][meet[sides[1]][mateSides[1]]];
    if (lines[anchor].includes(center)) continue;
    const [r0, c0, s0] = sides.map((line, d) =>
      lines[join[vertices[d]][meet[line][anchor]]].includes(center));
    if ((!c0 && s0) || (r0 && c0 && s0)) continue;
    if (!c0 && !s0) {
      const protectedRows = mateSides.filter(l => vertices.every(p => !lines[l].includes(p)))
        .map(l => meet[join[a][meet[sides[0]][l]]][anchor]);
      if (protectedRows.includes(meet[join[c][center]][anchor]) &&
          !protectedRows.includes(meet[join[b][center]][anchor])) continue;
    }
    return {vertices, mates: paired, center, sides, mateSides, anchor};
  }
  throw new Error('No permissible orientation of a failure');
}

function findFailure({points, lines, join, meet}) {
  for (const a of points) for (const b of points.slice(a + 1)) {
    const ab = join[a][b];
    for (const c of points.slice(b + 1)) {
      if (lines[ab].includes(c)) continue;
      const ac = join[a][c], bc = join[b][c];
      for (const o of points) {
        if ([ab, ac, bc].some(l => lines[l].includes(o))) continue;
        for (const aa of lines[join[a][o]]) {
          if (aa === a || aa === o) continue;
          for (const bb of lines[join[b][o]]) {
            if (bb === b || bb === o) continue;
            for (const cc of lines[join[c][o]]) {
              if (cc === c || cc === o) continue;
              const mateSides = [join[aa][bb], join[aa][cc], join[bb][cc]];
              if (new Set(mateSides).size < 3) continue;
              const z = meet[ab][mateSides[0]], y = meet[ac][mateSides[1]];
              if (z === y) continue;
              const anchor = join[z][y];
              if (lines[anchor].includes(meet[bc][mateSides[2]])) continue;
              return orientFailure({lines, join, meet}, [a, b, c], [aa, bb, cc], o);
            }
          }
        }
      }
    }
  }
  return null;
}

function chartFromFailure(q, plane, failure, options) {
  const n = q - 1, size = n * n;
  const {points, lines, join, meet} = plane;
  const {vertices, mates, center, sides, mateSides, anchor} = failure;
  const axisPoints = sides.map(side => meet[side][anchor]);
  const inside = point => sides.every(side => !lines[side].includes(point));
  const ids = selectMobile(n, options.removed, options.rectangle, options.rowDeficits).ids;
  const fullRows = range(n).filter(r => ids.filter(i => Math.floor(i / n) === r).length === n);
  const centerPoints = vertices.map(a => meet[join[a][center]][anchor]);
  const positiveCenter = centerPoints.filter(inside);
  assert.equal(new Set(positiveCenter).size, positiveCenter.length);
  const type = centerPoints.map(point => positiveCenter.indexOf(point) + 1);
  const protectedPoints = [...new Set(mateSides.filter(l => vertices.every(a => !lines[l].includes(a)))
    .map(side => meet[join[vertices[0]][meet[sides[0]][side]]][anchor]).filter(inside))];
  const protectedLabels = new Set(protectedPoints.filter(p => positiveCenter.includes(p))
    .map(p => positiveCenter.indexOf(p) + 1));
  const sparePoints = protectedPoints.filter(p => !positiveCenter.includes(p));
  const moved = placeCenter(n, type, protectedLabels, sparePoints.length, fullRows);
  const labels = Array(n - 1).fill(null);
  moved.forEach((label, d) => { if (label) labels[label - 1] = centerPoints[d]; });
  const emptyRows = fullRows.filter(r => r !== 0 && labels[r - 1] === null);
  sparePoints.forEach((point, i) => { labels[emptyRows[i] - 1] = point; });
  const rest = lines[anchor].filter(p => inside(p) && !labels.includes(p));
  for (let i = 0; i < labels.length; i++) if (labels[i] === null) labels[i] = rest.shift();
  assert.equal(rest.length, 0);
  if (options.pencilLex) {
    const {fixed, movable} = pencilLabelGroups(n, fullRows, moved);
    const movingImages = fixed.filter(k => k !== 0).map(k => {
      const rowExterior = meet[join[vertices[0]][labels[k - 1]]][sides[0]];
      const pencilLine = join[rowExterior][axisPoints[1]];
      const symbolExterior = meet[pencilLine][sides[2]];
      const symbolPoint = meet[join[vertices[2]][symbolExterior]][anchor];
      const label = labels.indexOf(symbolPoint) + 1;
      assert(label > 0, 'the pencil permutation fixes zero');
      return label;
    }).filter(k => movable.includes(k));
    assert.equal(new Set(movingImages).size, movingImages.length);
    const ordered = [...movingImages, ...movable.filter(k => !movingImages.includes(k))]
      .map(k => labels[k - 1]);
    movable.forEach((k, i) => { labels[k - 1] = ordered[i]; });
  }
  const pencils = vertices.map((vertex, d) =>
    [axisPoints[d], ...labels].map(point => join[vertex][point]));
  const exterior = pencils.map((pencil, d) => pencil.map(line => meet[sides[d]][line]));
  const L = Array(size), M = Array(size);
  const index = Array(points.length).fill(-1);
  for (const point of points.filter(inside)) {
    const [r, c, k] = pencils.map(pencil => pencil.findIndex(line => lines[line].includes(point)));
    assert(r >= 0 && c >= 0 && k >= 0);
    index[point] = n * r + c;
    L[index[point]] = k;
  }
  const mobile = Array(size);
  for (const line of range(lines.length).filter(l => vertices.every(p => !lines[l].includes(p)))) {
    const [r, c, k] = exterior.map(axis => axis.indexOf(axis.find(point => lines[line].includes(point))));
    assert(r >= 0 && c >= 0 && k >= 0);
    mobile[n * r + c] = line;
    M[n * r + c] = k;
  }
  assert.equal(mobile[0], anchor);
  const B = Array.from({length: size}, () => Array(size).fill(false));
  for (const [id, line] of mobile.entries()) {
    for (const point of lines[line]) if (index[point] >= 0) B[index[point]][id] = true;
  }

  const matePoints = mates.map((point, d) => index[point] >= 0 ? index[point]
    : size + n * d + exterior[d].indexOf(point));
  const chosenLines = mateSides.map(line => {
    const id = mobile.indexOf(line);
    if (id >= 0) {
      const compact = ids.indexOf(id);
      assert(compact >= 0, 'the deletion removed a mate side');
      return [0, compact, 0];
    }
    const d = pencils.findIndex(pencil => pencil.includes(line));
    assert(d >= 0);
    return [1, d, pencils[d].indexOf(line)];
  });
  const seed = (kind, coords) => {
    if (kind === 'DO') return coords[0] === index[center] && coords[1] === L[index[center]];
    if (kind === 'DP') return coords[1] === matePoints[coords[0]];
    if (kind === 'DL') return chosenLines[coords[0]].every((x, i) => x === coords[i + 1]);
    throw new Error('Unknown seed variable kind ' + kind);
  };
  return {chart: {L, M, B}, seed};
}

function verifyLayouts() {
  const n = 11;
  const labelRows = range(n - 1).map(i => i + 1);
  const supports = range(1 << labelRows.length).map(mask =>
    labelRows.filter((_, i) => mask & (1 << i))).filter(rows => rows.length <= 3);
  const summaries = [];
  for (const kept of [7, 6, 5, 4]) {
    const full = range(kept);
    const choices = centersForRows(n, full).map(xs => xs.join(''));
    let inspected = 0;
    for (const type of centerTypes()) for (const support of supports) {
      const positives = type.filter(k => k);
      const protectedLabels = new Set(support.filter(k => positives.includes(k)));
      const [, column, symbol] = type;
      if (column && symbol && protectedLabels.has(symbol) && !protectedLabels.has(column)) {
        protectedLabels.delete(symbol);
        protectedLabels.add(column);
      }
      const spare = support.length - protectedLabels.size;
      const placed = placeCenter(n, type, protectedLabels, spare, full);
      assert(choices.includes(placed.join('')));
      assert.equal(new Set(placed.filter(k => k)).size, positives.length);
      for (const k of protectedLabels) assert(full.includes(placed[type.indexOf(k)]));
      assert(full.filter(k => k && !placed.includes(k)).length >= spare);
      inspected++;
    }
    summaries.push({keptRows: kept, inspected, choices});
  }
  assert.deepEqual(summaries.map(row => row.choices.length), [5, 6, 9, 17]);
  return summaries;
}

if (require.main === module) {
  const [, , path, order = '9', removed = '0', ...flags] = process.argv;
  if (path === '--centers') {
    for (const row of verifyLayouts()) console.log(JSON.stringify(row));
  } else {
    const q = Number(order);
    const deficit = Number(removed);
    const pencilLex = flags.includes('pencil-lex');
    const rowDeficit = pencilLex ? q - 2 : q - 1;
    const rowDeficits = [];
    for (let left = deficit; left > 0; left -= rowDeficit) rowDeficits.push(Math.min(left, rowDeficit));
    const options = {bothSquares: true, nonDesargues: true, exactPairs: true, removed: deficit,
      rowDeficits: deficit ? rowDeficits : undefined, pencilLex};
    const plane = readPlane(path, q);
    const failure = findFailure(plane);
    assert(failure, 'no non-Desarguesian configuration found');
    const {chart, seed} = chartFromFailure(q, plane, failure, options);
    const {checked, clauses, variables, total} = checkTriangleWitness(q, chart, options, seed);
    console.log(JSON.stringify({q, checked, clauses, variables, total, failure}));
  }
}

module.exports = {readPlane, findFailure, chartFromFailure};
