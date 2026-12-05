'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const {createHash} = require('node:crypto');

// The accepted Deficit19 proof was published by Left to Solve under Apache-2.0.
const upstreamRevision = '1c0dc481caf15fcb6713e694ecd98154685bf387';
const upstreamSource =
  'proofs/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R1.H2.lean';
const upstreamHash = '8071d7e03970974a89419272f68674a708a34a2801ee5f02ba1b26849ca36097';

function slice(source, start, end) {
  const begin = source.indexOf(start);
  assert(begin >= 0, 'missing source marker: ' + start);
  const stop = source.indexOf(end, begin + start.length);
  assert(stop > begin, 'missing end marker: ' + end);
  return source.slice(begin, stop).trimEnd();
}

function replaceOnce(source, before, after) {
  const first = source.indexOf(before);
  assert(first >= 0 && source.indexOf(before, first + before.length) === -1,
    'expected exactly one source pattern: ' + before);
  return source.slice(0, first) + after + source.slice(first + before.length);
}

function adaptFrame(source) {
  return slice(source, 'section Frame138', 'theorem root_two_distance_bound')
    .replace('section Frame138', 'section Frame137')
    .replace('dot_vVec_self_138', 'dot_vVec_self_137')
    .replace('finrank_range_projLin_138', 'finrank_range_projLin_137')
    .replaceAll('Fintype.card L = 138', 'Fintype.card L = 137')
    .replaceAll('= 19 := by', '= 20 := by') + '\nend Frame137';
}

function adaptClassification(source) {
  const roots = slice(source, 'namespace Order12.Deficit19Roots',
    '/- Stage 3: Nonbipartite');
  const oldProof = slice(roots, 'theorem actual_unsigned_edge_model', '\nend ADEModel');
  const rankProof = slice(oldProof, '  have hm_le19 :', '  -- Apply dynkin_integral_model!');
  let proof = replaceOnce(oldProof, rankProof,
    '  have hspan : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range α) := by\n' +
    '    apply le_antisymm\n' +
    '    · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩\n' +
    '      obtain ⟨c, hc⟩ := hu_span p; rw [hc]\n' +
    '      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)\n' +
    '    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hα_in_span i\n' +
    '  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = m := by\n' +
    '    rw [hspan, finrank_span_eq_card hα_li, Fintype.card_fin]\n' +
    '  have hm_ge12 : 12 ≤ m := hrank ▸ hrank12\n' +
    '  have hm_le20 : m ≤ 20 := hrank ▸ hdim');
  const oldSignature = slice(proof, '    (hR78 :', '    ∃ (V : Type)');
  proof = replaceOnce(proof, oldSignature,
    '    (hrank12 : 12 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)))\n' +
    '    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ 20)\n' +
    '    (hdeg : ∀ p, 5 ≤ (univ.filter (adj p)).card)\n' +
    '    (hcomm4 : ∀ p q, p ≠ q → ¬ adj p q → (univ.filter (adj p) ∩ univ.filter (adj q)).card ≤ 4)\n' +
    '    (hconnR : ∀ p q : R, ∃ k, Walk adj k p q) :');
  proof = proof.replace('theorem actual_unsigned_edge_model', 'theorem unsignedEdgeModelOfRank')
    .replaceAll('Fintype.card V ≤ 20', 'Fintype.card V ≤ 21')
    .replace('have h14 := hdeg14 p', 'have hmin := hdeg p');
  return replaceOnce(roots, oldProof, proof);
}

const [, , original, rootBound, output, ...fragments] = process.argv;
assert(original && rootBound && output,
  'usage: node experiments/reuse-deficit19-ade.cjs UPSTREAM.lean ROOT_BOUND.lean OUTPUT.lean [LEAN_FRAGMENT ...]');
const upstream = fs.readFileSync(original, 'utf8').replace(/\r\n/g, '\n');
assert.equal(createHash('sha256').update(upstream).digest('hex'), upstreamHash,
  'the adapter expects the accepted upstream revision');
const bound = replaceOnce(fs.readFileSync(rootBound, 'utf8').replace(/\r\n/g, '\n'),
  'import Mathlib\n', '');
const incidence = slice(upstream, 'section Incidence', 'theorem moments_of_138') + '\nend Incidence';
const pencil = slice(upstream, 'theorem extend_at_degree_twelve', '/- ## Section 2:');
const walk = slice(upstream, '/-- Elementary graph walk.', 'private lemma lagrange_pointwise');
const walkToFun = slice(upstream, 'lemma Walk.toFun', '/- ## Step 1:');
const source = [
  'import Mathlib',
  '/- Adapted from ' + upstreamSource + ' at ' + upstreamRevision + ' (Apache-2.0).',
  '   Changes: retain reusable declarations, specialize the frame to 137 blocks,',
  '   and use rank and degree bounds directly in the unsigned edge model. -/',
  'open Finset',
  bound,
  'namespace Order12.Deficit19',
  pencil,
  incidence,
  walk,
  walkToFun,
  adaptFrame(upstream),
  'end Order12.Deficit19',
  adaptClassification(upstream),
];
const wrapper = `namespace Order12.Deficit20

open Finset Order12.Deficit19

theorem rootUnsignedCoordinates {R P : Type} [Fintype R] [Fintype P]
    [DecidableEq R] [DecidableEq P]
    (u : R → P → ℝ) (v : P → ℝ) (adj : R → R → Prop) [DecidableRel adj]
    (hnorm : ∀ p, dot (u p) (u p) = 2)
    (hgram : ∀ p q, p ≠ q → dot (u p) (u q) = 0 ∨ dot (u p) (u q) = 1)
    (hcommon : ∀ p, dot v (u p) = 2)
    (hadj : ∀ p q, adj p q ↔ p ≠ q ∧ dot (u p) (u q) = 1)
    (h70 : 70 ≤ Fintype.card R)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ 20)
    (hdeg : ∀ p, 5 ≤ (univ.filter (adj p)).card)
    (hcomm4 : ∀ p q, p ≠ q → ¬ adj p q → (univ.filter (adj p) ∩ univ.filter (adj q)).card ≤ 4)
    (hconnR : ∀ p q : R, ∃ k, Walk adj k p q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (e1 e2 : R → V),
      Fintype.card V ≤ 21 ∧
      (∀ p, e1 p ≠ e2 p) ∧
      (∀ p q : R, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q) ∧
      (∀ p q : R, dot (u p) (u q) =
        dot (fun k : V => (if k = e1 p then (1 : ℝ) else 0) + (if k = e2 p then 1 else 0))
            (fun k : V => (if k = e1 q then (1 : ℝ) else 0) + (if k = e2 q then 1 else 0))) ∧
      (∀ k : V, ∃ p, e1 p = k ∨ e2 p = k) ∧
      (∀ a b : V, ∃ k, Walk (fun x y : V =>
         ∃ p, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b) := by
  have hlower := affineRootSpanRankAtLeastTwelve u v hnorm hgram hcommon h70
  exact Order12.Deficit19Roots.ADEModel.unsignedEdgeModelOfRank
    u adj hnorm hgram hadj hlower hdim hdeg hcomm4 hconnR

end Order12.Deficit20
`;
source.push(wrapper);
for (const fragment of fragments) {
  source.push(fs.readFileSync(fragment, 'utf8').replace(/^import Mathlib\r?\n/, ''));
}
fs.writeFileSync(output, source.join('\n\n') + '\n');
