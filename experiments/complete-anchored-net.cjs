'use strict';

const assert = require('node:assert/strict');
const {checkAffineClasses, fieldTriangle, triangleNet, verifyDimacsAssignment} =
  require('./triangle-sat.cjs');

const range = n => Array.from({length: n}, (_, i) => i);

function completeWithAnchor(q, classes, anchor) {
  const deficiency = q + 1 - classes.length;
  assert(deficiency >= 2);
  const old = checkAffineClasses(q, classes);
  const points = range(q ** 2);
  const bits = points.map(p => 1n << BigInt(p));
  const maskOf = pts => pts.reduce((mask, p) => mask | bits[p], 0n);
  const asLine = pts => ({pts, mask: maskOf(pts)});
  const anchorSet = new Set(anchor);
  assert.equal(anchorSet.size, q);
  for (const t of anchor) {
    assert(Number.isInteger(t) && t >= 0 && t < q ** 2);
    assert(anchor.every(u => !old[t].has(u)));
  }

  const stats = {deficiency, local: [], alignNodes: 0};
  function localBundles(t) {
    const groups = classes[0].filter(line => !line.includes(t)).map(line =>
      line.filter(p => !anchorSet.has(p) && !old[t].has(p)));
    assert.equal(groups.length, q - 1);
    assert(groups.every(group => group.length === deficiency - 1));
    const possible = groups.flat();
    const lines = [];
    let lineNodes = 0;
    function transversal(choices, line) {
      lineNodes++;
      if (!choices.length) {
        lines.push(asLine([t, ...line]));
        return;
      }
      const pivot = choices.reduce((best, group) => group.length < best.length ? group : best);
      for (const p of pivot) {
        line.push(p);
        transversal(choices.filter(group => group !== pivot)
          .map(group => group.filter(other => !old[p].has(other))), line);
        line.pop();
      }
    }
    transversal(groups, []);
    assert.equal(new Set(lines.map(line => line.mask)).size, lines.length);
    if (q > (deficiency - 1) ** 2) {
      assert(lines.length <= deficiency - 1);
    }

    const usable = new Map(possible.map(p => [p, []]));
    const withoutAnchor = lines.map(line => ({line, mask: line.mask ^ bits[t]}));
    for (const entry of withoutAnchor) {
      for (const p of entry.line.pts.slice(1)) usable.get(p).push(entry);
    }
    const bundles = [];
    let bundleNodes = 0;
    function exactCover(remaining, bundle) {
      bundleNodes++;
      if (remaining === 0n) {
        assert.equal(bundle.length, deficiency - 1);
        bundles.push(bundle.slice());
        return;
      }
      let needed = null;
      for (const p of possible) {
        if (!(remaining & bits[p])) continue;
        const choices = usable.get(p).filter(entry => (entry.mask & remaining) === entry.mask);
        if (!choices.length) return;
        if (!needed || choices.length < needed.length) needed = choices;
      }
      for (const entry of needed) {
        bundle.push(entry.line);
        exactCover(remaining ^ entry.mask, bundle);
        bundle.pop();
      }
    }
    exactCover(maskOf(possible), []);
    stats.local.push({t, lines: lines.length, lineNodes, bundles: bundles.length, bundleNodes});
    return bundles;
  }

  function orderByParallelism(reference, other) {
    const ordered = [];
    for (const a of reference) {
      let parallel = null;
      for (const b of other) {
        const intersection = a.mask & b.mask;
        if (intersection & (intersection - 1n)) return null;
        if (intersection) continue;
        if (parallel) return null;
        parallel = b;
      }
      if (!parallel) return null;
      ordered.push(parallel);
    }
    return new Set(ordered).size === ordered.length ? ordered : null;
  }

  const bundles = anchor.map(localBundles);
  if (bundles.some(at => at.length === 0)) return {status: 'inconsistent', stage: 'local', stats};
  let aligned;
  function search(remaining, selected) {
    stats.alignNodes++;
    if (!remaining.length) {
      aligned = selected.slice();
      return;
    }
    const pivot = remaining.reduce((best, at) => at.length < best.length ? at : best);
    for (const bundle of pivot) {
      const choices = remaining.filter(at => at !== pivot).map(at =>
        at.filter(other => {
          const order = orderByParallelism(bundle, other);
          return order && order.every((line, i) => line === other[i]);
        }));
      search(choices, [...selected, bundle]);
      if (aligned) return;
    }
  }
  for (const reference of bundles[0]) {
    const remaining = bundles.slice(1).map(at => at.flatMap(bundle => {
      const order = orderByParallelism(reference, bundle);
      return order ? [order] : [];
    }));
    search(remaining, [reference]);
    if (aligned) break;
  }
  if (!aligned) return {status: 'inconsistent', stage: 'alignment', stats};

  const newClasses = range(deficiency - 1).map(color => aligned.map(bundle => bundle[color].pts));
  const nearly = [...classes, ...newClasses];
  assert.equal(nearly.length, q);
  const joined = checkAffineClasses(q, nearly);
  const last = [];
  const unused = new Set(points);
  while (unused.size) {
    const p = unused.values().next().value;
    const line = points.filter(x => !joined[p].has(x));
    assert.equal(line.length, q);
    for (const x of line) assert(unused.delete(x));
    last.push(line);
  }
  assert(last.some(line => line.every(x => anchorSet.has(x))));
  const complete = [...nearly, last];
  assert(checkAffineClasses(q, complete).every(p => p.size === q ** 2 - 1));
  return {status: 'completed', complete, stats};
}

function fromTriangle(q, omitted, chart) {
  const n = q - 1;
  const r = n - omitted;
  const anchor = [n ** 2 + 2 * n, ...range(n).map(c => n * r + c)];
  return completeWithAnchor(q, triangleNet(n, chart, omitted), anchor);
}

function report(q, result) {
  const data = {q, status: result.status, stage: result.stage,
    completedClasses: result.complete?.length,
    search: result.stats};
  console.log(JSON.stringify(data));
}

if (require.main === module) {
const [command, orderText, omittedText, path] = process.argv.slice(2);
const q = Number(orderText);
const omitted = Number(omittedText);
if (command === 'field') report(q, fromTriangle(q, omitted, fieldTriangle(q)));
else if (command === 'verify') {
  verifyDimacsAssignment(q - 1, path, {removed: (q - 1) * omitted, bothSquares: true},
    chart => report(q, fromTriangle(q, omitted, chart)));
} else throw new Error('Use field ORDER OMITTED, or verify ORDER OMITTED MODEL');
}
module.exports = {completeWithAnchor};
