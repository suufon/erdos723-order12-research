'use strict';
const assert = require('node:assert/strict');

function squarefree(n) {
  for (let k = 2; k * k <= n; k++) if (n % (k * k) === 0) return false;
  return true;
}
const mod = (n, p) => ((n % p) + p) % p;

for (const [dimensionNorm, squarefreeFactors, oddDefectFactors] of [
  [20, [1,2,3,5,6,10,15,30], null],
  [28, [1,2,3,6,7,14,21,42], [1,21]],
  [44, [1,2,3,6,11,22,33,66], [1,33]],
]) {
  const energy = 12 * dimensionNorm;
  const divisors = Array.from({length: energy}, (_, i) => i + 1)
    .filter(i => energy % i === 0 && squarefree(i));
  assert.deepEqual(divisors, squarefreeFactors);
  if (oddDefectFactors) {
    assert.deepEqual(divisors.filter(d => d % 4 === 1), oddDefectFactors);
    assert.equal(energy / oddDefectFactors[1], 16);
  }

  const prime = dimensionNorm / 4;
  for (let t = 0; t < dimensionNorm; t++) {
    for (let z = 0; z < dimensionNorm; z++) {
      if ((z*z - t*t) % dimensionNorm) continue;
      assert.equal(mod(z-t, 2), 0);
      if (t % prime === 0) {
        assert.equal(mod(z, prime), 0);
        continue;
      }
      const sign = mod(z - t, prime) === 0 ? 1 : -1;
      assert.equal(mod(sign*z - t, 2*prime), 0);
      for (let v = 0; v < dimensionNorm; v++) {
        for (let w = 0; w < dimensionNorm; w++) {
          if ((w*w - v*v) % dimensionNorm || (z*w - t*v) % dimensionNorm) continue;
          assert.equal(mod(sign*w - v, 2*prime), 0);
        }
      }
    }
  }
}

const residues = new Set([0,1,2,3,4].map(x => x*x % 5));
assert(!residues.has(2) && !residues.has(3) && 240 % 25 !== 0);
for (const factor of [6,10,30]) assert(240 / (4 * factor) <= 10 && factor % 4 === 2);
assert.equal(240 / 15, 16);
const possible = [];
for (let defect = 0; defect <= 8; defect++) {
  for (const t of [0,5,10]) for (let z = 1; z <= 4; z++) {
    if ((t-defect)%2 || (t-z)%2 ||
        5*z*z > t*t + 20*(defect-Math.max(defect,t))) continue;
    possible.push([defect, t, z]);
    assert(defect >= 5 && z <= 2);
  }
}
assert.equal(Math.floor(120 / (5*3)) * 4, 32);
assert(32 < 240 / 5);
console.log(JSON.stringify({ verified: true, reflectionNorms: [20,28,44], squarefreeFiveBounds: possible }));
