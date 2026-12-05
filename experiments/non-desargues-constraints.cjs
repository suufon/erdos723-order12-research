'use strict';

const assert = require('node:assert/strict');
const range = n => Array.from({length: n}, (_, i) => i);

function centerTypes() {
  return [[0, 1, 2], [1, 2, 3], [0, 0, 1], [1, 0, 2], [1, 0, 0]];
}

function placeCenter(n, type, protectedLabels, spareRequired, completeRows) {
  const positives = type.filter(k => k !== 0);
  const available = completeRows.filter(k => k !== 0);
  assert(completeRows.includes(0) && available.length >= 3);
  const excess = Math.max(0, positives.length + spareRequired - available.length);
  const move = new Set(positives.filter(k => !protectedLabels.has(k)).reverse().slice(0, excess));
  assert.equal(move.size, excess);
  const unavailable = range(n).filter(k => !completeRows.includes(k));
  let kept = 0, removed = 0;
  return type.map(k => k === 0 ? 0 : move.has(k) ? unavailable[removed++] : available[kept++]);
}

function centersForRows(n, completeRows) {
  const centers = new Map();
  for (const type of centerTypes()) {
    const positives = type.filter(k => k !== 0);
    for (const mask of range(1 << positives.length)) {
      const protectedLabels = new Set(positives.filter((_, i) => mask & (1 << i)));
      const [_, column, symbol] = type;
      if (column && symbol && protectedLabels.has(symbol) && !protectedLabels.has(column)) continue;
      const maxSpare = Math.min(3 - protectedLabels.size, n - 1 - positives.length);
      for (let spare = 0; spare <= maxSpare; spare++) {
        const center = placeCenter(n, type, protectedLabels, spare, completeRows);
        centers.set(center.join(''), center);
      }
    }
  }
  return [...centers.values()];
}

function pencilLabelGroups(n, completeRows, center) {
  const fixedLabels = new Set([...completeRows, ...center]);
  return {
    fixed: range(n).filter(k => fixedLabels.has(k)),
    movable: range(n).filter(k => !fixedLabels.has(k)),
  };
}

function constrainFailure({n, mobile, L, M, B, variable, clause, exactlyOne, centerCase, pencilLex}) {
  assert(M && n >= 7, 'non-desargues requires both squares and seven labels');
  const completeRows = range(n).filter(r => mobile.filter(([u]) => u === r).length === n);
  assert(completeRows.includes(0) && completeRows.length >= 4,
    'retain mobile row zero and at least three other complete rows');
  const labels = range(n);
  const size = n * n;
  const ext = (d, k) => size + d * n + k;
  const cells = range(size);
  const pointChoices = range(3).map(d =>
    [...cells, ...labels.map(k => ext(d, k))].map(point =>
      ({point, selected: variable('DP', d, point)})));
  for (const points of pointChoices) exactlyOne('desargues', points.map(p => p.selected));

  const byRowInColumnZero = labels.map(r => mobile.findIndex(([u, v]) => u === r && v === 0));
  if (pencilLex) {
    assert(byRowInColumnZero.every(j => j >= 0) &&
      mobile.every(([r, c]) => !c || completeRows.includes(r)),
    'pencil-lex requires every incomplete row to retain just column zero');
  }
  const centerChoices = [];
  const centers = centersForRows(n, completeRows).filter(type => !centerCase || type.join('') === centerCase);
  assert(centers.length, 'unknown Desargues center type');
  for (const [r, c, k] of centers) {
    const point = n * r + c;
    const center = variable('DO', point, k);
    centerChoices.push(center);
    clause('desargues', [-center, L[point][k]]);
    if (pencilLex) {
      const {fixed, movable} = pencilLabelGroups(n, completeRows, [r, c, k]);
      for (const [i, row] of fixed.entries()) for (let j = 1; j < movable.length; j++) {
        // Moving images of fixed rows must use the earliest labels in first-occurrence order.
        clause('pencilOrder', [-center, -M[byRowInColumnZero[row]][movable[j]],
          ...fixed.slice(0, i).map(s => M[byRowInColumnZero[s]][movable[j - 1]])]);
      }
    }
    for (const [d, points] of pointChoices.entries()) {
      const wanted = [r, c, k][d];
      for (const {point: candidate, selected} of points) {
        const forbid = () => clause('desargues', [-center, -selected]);
        if (candidate === point) forbid();
        else if (candidate >= size) {
          if (candidate !== ext(d, wanted)) forbid();
        } else if (d === 2) {
          clause('desargues', [-center, -selected, L[candidate][wanted]]);
        } else {
          const coordinate = d === 0 ? Math.floor(candidate / n) : candidate % n;
          if (coordinate !== wanted) forbid();
        }
      }
    }
  }
  exactlyOne('desargues', centerChoices);

  function pinSide(role, endpoints, pencilDirection, mobileAllowed, pencilLabels, missingSymbol) {
    const choices = [];
    function attach(kind, first, k, contains, symbol) {
      const selected = variable('DL', role, kind, first, k);
      choices.push(selected);
      if (symbol) clause('desargues', [-selected, symbol]);
      for (const d of endpoints) for (const {point, selected: atPoint} of pointChoices[d]) {
        const incident = contains(point);
        if (incident !== true) clause('desargues', incident
          ? [-selected, -atPoint, incident] : [-selected, -atPoint]);
      }
    }
    for (const [j, [u, v]] of mobile.entries()) {
      if (!mobileAllowed(u, v)) continue;
      attach(0, j, 0, point => {
        if (point < size) return B[point][j];
        const d = Math.floor((point - size) / n);
        const k = (point - size) % n;
        if (d === 2) return M[j][k];
        return k === (d === 0 ? u : v);
      }, missingSymbol ? M[j][0] : null);
    }
    for (const k of pencilLabels) {
      attach(1, pencilDirection, k, point => {
        if (point >= size) return point === ext(pencilDirection, k);
        if (pencilDirection === 2) return L[point][k];
        return k === (pencilDirection === 0 ? Math.floor(point / n) : point % n);
      });
    }
    exactlyOne('desargues', choices);
  }
  pinSide(0, [0, 1], 2, (r, c) => r !== 0 && c !== 0, [0], true);
  pinSide(1, [0, 2], 1, (r, c) => r !== 0 && c === 0, [0], false);
  pinSide(2, [1, 2], 0, r => r !== 0, labels.slice(1), false);
  return centers.map(type => type.join(''));
}

module.exports = {constrainFailure, centerTypes, placeCenter, centersForRows, pencilLabelGroups};
