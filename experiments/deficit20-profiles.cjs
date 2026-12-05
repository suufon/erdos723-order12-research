'use strict';

const assert = require('node:assert/strict');
const { writeFileSync } = require('node:fs');

// Deficit and graph constraints come from the fractional incidence Gram
// matrix. At deficit 19, reproduce the profiles in the checked LTS proof.
function enumerate(total) {
  const max = total - 12;
  const mass = 13 * total;
  const excess = total * (total - 14);
  const n = Array(max + 1).fill(0);
  let momentProfiles = 0;
  const profiles = [];

  function moment(d, left, used) {
    if (d < 3) {
      if (left || used > mass || (mass - used) % 2) return;
      n[2] = (mass - used) / 2;
      n[0] = 157 - n.reduce((sum, value, j) => sum + (j ? value : 0), 0);
      if (n[0] < 0) return;
      momentProfiles++;
      const result = [];
      for (let e = 2; e <= max; e++) {
        if (!n[e]) continue;
        const stats = neighborBudget(e);
        if (!stats) return;
        result[e] = stats;
      }
      profiles.push(analyze(n.slice(), result));
      return;
    }
    for (let k = 0; k * d * (d - 2) <= left; k++) {
      n[d] = k;
      moment(d - 1, left - k * d * (d - 2), used + k * d);
    }
  }

  function neighborBudget(d) {
    const target = d * (max - d);
    let minHigh = Infinity, maxHigh = -Infinity, patterns = 0;
    function count(j, left, used) {
      if (j === 2) {
        const need2 = 12 * d - used;
        if (left || need2 < 0 || need2 > n[2] - +(d === 2)) return;
        minHigh = Math.min(minHigh, used);
        maxHigh = Math.max(maxHigh, used);
        patterns++;
        return;
      }
      const upper = j * (max - j) < d - 2 ? 0 : n[j] - +(j === d);
      for (let k = 0; k <= upper && k * (j - 2) <= left; k++) {
        count(j - 1, left - k * (j - 2), used + k);
      }
    }
    count(max, target, 0);
    return patterns ? { minHigh, maxHigh, patterns } : undefined;
  }

  function analyze(counts, neighbors) {
    const n2 = counts[2];
    const minimumDegree = 24 - neighbors[2].maxHigh;
    const minimumComponent = 1 + minimumDegree +
      Math.ceil(Math.max(0, minimumDegree * (minimumDegree - 13)) / 4);
    const n2adjUpper = counts.map((n, j) =>
      j < 3 || n === 0 ? 0 : Math.min(n2, 12 * j - neighbors[j].minHigh));
    const maximalSmallSide = Math.floor(n2 / 2);
    const lambda = Array.from({ length: 51 }, (_, i) => i);
    const rhs = (lam, s) => 8 * (max - 2) * lam * s +
      counts.reduce((sum, n, j) =>
        j < 3 ? sum : sum + n * Math.max(0, n2adjUpper[j] - (j - 2) * lam) ** 2, 0);
    const connectionWitness = 2 * minimumComponent > n2 ? 'size' :
      lambda.find(lam => [minimumComponent, maximalSmallSide].every(s =>
        rhs(lam,s) < 16 * s * (n2 - s))) ?? null;
    const halfCandidates = [];
    for (let dimension = 1; dimension <= total; dimension++) {
      if (2 * n2 > 13 * dimension || 2 * n2 > dimension * (dimension - 1)) continue;
      for (let d = Math.ceil(dimension / 4); d <= max; d++) {
        if (!counts[d]) continue;
        const need = 14 - d;
        const available = counts.slice(d).reduce((sum,n) => sum+n,0);
        const energy = 4 * (13 * dimension - 2 * n2);
        if (need <= available && need * dimension <= energy) {
          halfCandidates.push({ dimension, d, need, available, energy });
        }
      }
    }
    return { counts, minimumDegree, minimumComponent, connectionWitness, halfCandidates };
  }

  moment(max, excess, 0);
  return {
    deficit: total, mass, excess, momentProfiles, localProfiles: profiles.length,
    minimumDefectTwo: Math.min(...profiles.map(p => p.counts[2])),
    minimumRootDegree: Math.min(...profiles.map(p => p.minimumDegree)),
    connectionsCertified: profiles.filter(p => p.connectionWitness !== null).length,
    halfIntegralNotExcluded: profiles.filter(p => p.halfCandidates.length).length,
    profiles,
  };
}

const controls = enumerate(19);
assert.equal(controls.localProfiles, 44);
assert.equal(controls.minimumDefectTwo, 78);
assert.equal(controls.minimumRootDegree, 14);
assert.equal(controls.connectionsCertified, 44);
assert.equal(controls.halfIntegralNotExcluded, 0);

for (const deficit of [19,20]) {
  const result = enumerate(deficit);
  if (process.argv[2]) writeFileSync(process.argv[2]+'-'+deficit+'.json', JSON.stringify(result,null,2)+'\n');
  const { profiles, ...small } = result;
  console.log(JSON.stringify({
    ...small,
    degreeExample: profiles.find(x => x.minimumDegree === result.minimumRootDegree),
    halfExample: profiles.find(x => x.halfCandidates.length),
  }));
}
