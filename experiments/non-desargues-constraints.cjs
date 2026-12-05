'use strict';

const assert = require('node:assert/strict');
const range = n => Array.from({length: n}, (_, i) => i);

function centerTypes() {
  return [[0, 1, 2], [1, 2, 3], [0, 0, 1], [1, 0, 2], [1, 0, 0]];
}

function constrainFailure({n, mobile, L, M, B, variable, clause, exactlyOne, centerCase}) {
  assert(M && n >= 7, 'non-desargues requires both squares and seven label rows');
  const completeRows = range(n).filter(r => mobile.filter(([u]) => u === r).length === n);
  assert(completeRows.slice(0, 7).every((r, i) => r === i) && completeRows.length >= 7,
    'the first seven mobile rows must be retained');
  const labels = range(n);
  const size = n * n;
  const ext = (d, k) => size + d * n + k;
  const cells = range(size);
  const pointChoices = range(3).map(d =>
    [...cells, ...labels.map(k => ext(d, k))].map(point =>
      ({point, selected: variable('DP', d, point)})));
  for (const points of pointChoices) exactlyOne('desargues', points.map(p => p.selected));

  const centerChoices = [];
  const centers = centerTypes().filter(type => !centerCase || type.join('') === centerCase);
  assert(centers.length, 'unknown Desargues center type');
  for (const [r, c, k] of centers) {
    const point = n * r + c;
    const center = variable('DO', point, k);
    centerChoices.push(center);
    clause('desargues', [-center, L[point][k]]);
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
}

module.exports = {constrainFailure, centerTypes};
