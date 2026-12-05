'use strict';

const assert = require('node:assert/strict');
const { readFileSync } = require('node:fs');

const values = [0,1,2];
const orders = values.flatMap(a => values.filter(b => b !== a).map(b => [a,b,3-a-b]));
const crossMask = (a,b) => values.reduce((bits,p) => bits | ((a & (1 << p)) ? b << (3*p) : 0), 0);
const allPairs = (1 << 9) - 1;

function haveOldCoordinateInCommon(x,y) {
  const [ar, ac, br, bc] = [x >> 2, x & 3, y >> 2, y & 3];
  return ar === br || ac === bc || (ar ^ ac) === (br ^ bc);
}

function layouts(active, order) {
  const doubles = active.flatMap((round,k) => round.flatMap(({l,n}) => n === 2 ? [12*k+l] : []));
  assert.equal(doubles.length, 3);
  return active.map((round,k) => {
    assert.equal(round.reduce((sum,x) => sum+x.n,0),3);
    const double = round.find(x => x.n === 2);
    if (double) {
      const missing = 1 << order[doubles.indexOf(12*k+double.l)];
      return [round.map(({l,n}) => ({l, subset: n === 2 ? 7 ^ missing : missing}))];
    }
    return orders.map(permutation => round.map(({l},i) => ({l, subset: 1 << permutation[i]})));
  });
}

function roundMasks(left,right,allowed) {
  const results = new Set();
  for (const a of left) for (const b of right) {
    let mask = 0;
    for (const x of a) {
      const y = b.find(item => item.l === x.l);
      if (y) mask |= crossMask(x.subset,y.subset);
    }
    if ((mask & allowed) === mask) results.add(mask);
  }
  return results;
}

function compatible(a,b,shared) {
  const target = shared ? allPairs ^ ((1 << 0) | (1 << 4) | (1 << 8)) : allPairs;
  const left = layouts(a, values);
  const attempts = [];
  for (const order of shared ? orders : [values]) {
    const right = layouts(b, order);
    let states = new Set([0]);
    const counts = [1];
    for (const [k,round] of left.entries()) {
      const masks = roundMasks(round,right[k],target);
      const next = new Set();
      for (const saved of states) for (const mask of masks) {
        if (!(saved & mask)) next.add(saved | mask);
      }
      states = next;
      counts.push(states.size);
      if (!states.size) break;
    }
    attempts.push(counts);
    if (states.has(target)) return { possible: true, attempts };
  }
  return { possible: false, attempts };
}

function inspect(rounds, selected, allocations) {
  const input = selected.map((cell,i) => values.map(g => rounds.map((round,k) =>
    round.flatMap((m,l) => allocations[i][12*k+l] === g ? [{l,n:m[cell]}] : []))));
  let checked = 0;
  const failures = [];
  for (const [i,x] of selected.entries()) {
    for (const [offset,y] of selected.slice(i+1).entries()) {
      const j = i+1+offset;
      for (const g of values) for (const h of values) {
        checked++;
        const result = compatible(input[i][g],input[j][h],haveOldCoordinateInCommon(x,y));
        if (!result.possible) failures.push({ cells:[x,y], triangles:[g,h], attempts:result.attempts });
      }
    }
  }
  return { selected, checked, failures };
}

if (require.main === module) {
  const [source,...cases] = process.argv.slice(2);
  const { rounds } = JSON.parse(readFileSync(source,'utf8'));
  for (const file of cases) {
    const { selected,status,allocations } = JSON.parse(readFileSync(file,'utf8'));
    assert.equal(status,'sat');
    const { checked,failures } = inspect(rounds,selected,allocations);
    console.log(JSON.stringify({file,selected,checked,incompatible:failures.length,example:failures[0]}));
  }
}

module.exports = { inspect, haveOldCoordinateInCommon };
