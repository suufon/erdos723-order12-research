'use strict';

const assert = require('node:assert/strict');
const {bckSquares} = require('./check-bck-five-mols.cjs');
const {classesFromLabels, covers, transversals} = require('./affine-ternary-completion.cjs');
const {checkAffineClasses} = require('./triangle-sat.cjs');

const q = 12;
const points = Array.from({length: q * q}, (_, i) => i);

for (const [set, squares] of bckSquares().entries()) {
  for (const [i, first] of squares.entries()) for (let j = i + 1; j < squares.length; j++) {
    const labels = [points.map(p => Math.floor(p / q)), points.map(p => p % q), first, squares[j]];
    const classes = classesFromLabels(q, labels);
    checkAffineClasses(q, classes);
    const origin = 0;
    const covered = points.filter(p => labels.some(label => label[p] === label[origin]));
    assert.equal(covered.length, 1 + 4 * (q - 1));
    const paths = [];
    transversals(q, classes, line => paths.push(line.filter(p => p !== origin)), origin);
    const reachable = new Set([...covered, ...paths.flat()]);
    const uncovered = points.filter(p => !reachable.has(p));
    const canExtendPencil = Boolean(covers(q * q, paths, covered).next().value);
    assert(paths.length > 0 && !canExtendPencil);
    console.log(JSON.stringify({set: set + 1, squares: [i + 1, j + 1],
      throughOrigin: paths.length, uncovered: uncovered.length, witness: uncovered[0],
      canExtendPencil}));
  }
}
