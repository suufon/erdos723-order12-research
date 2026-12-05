import Mathlib

open scoped BigOperators Matrix

namespace Order12.Deficit20

private theorem sumIndicator {P : Type} [Fintype P] [DecidableEq P]
    (S : Finset P) (f : P → ℤ) :
    (∑ p, (if p ∈ S then (1 : ℤ) else 0) * f p) = ∑ p ∈ S, f p := by
  simp [ite_mul]

theorem noSmallCutSizes {s N : ℤ} (hs : 13 ≤ s) (hN : N ≤ 40)
    (hmass : 4 * s + 3 * N ≤ 260)
    (hcs : 100 * s ≤ (s + N) * (s + 9)) : False := by
  have hs9 : 0 ≤ s + 9 := by omega
  by_cases h35 : s ≤ 35
  · have hmul := mul_le_mul_of_nonneg_right hN hs9
    have hprod : 0 ≤ (s - 13) * (35 - s) := mul_nonneg (by omega) (by omega)
    nlinarith only [hcs, hmul, hprod, hs]
  · have hmul := mul_le_mul_of_nonneg_right hmass hs9
    have hprod : 0 ≤ (s - 35) * (s + 84) := mul_nonneg (by omega) (by omega)
    nlinarith only [hcs, hmul, hprod]

theorem noSmallGramComponent {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ) (S H : Finset P)
    (hSym : Gᵀ = G)
    (hGram : G * G = 12 * G + Matrix.vecMulVec d d)
    (hrow : ∀ p, ∑ q, G p q = 13 * d p)
    (hroot : ∀ p ∈ S, d p = 2)
    (hsmall : 13 ≤ S.card) (hhigh : (H.card : ℤ) ≤ 40)
    (hmass : 4 * (S.card : ℤ) + 3 * (H.card : ℤ) ≤ 260)
    (hseal : ∀ p ∉ S ∪ H, ∀ q ∈ S, G p q = 0) : False := by
  classical
  let x : P → ℤ := fun p => if p ∈ S then 1 else 0
  let K : Matrix P P ℤ := G - 6
  let y : P → ℤ := K *ᵥ x
  let ones : P → ℤ := fun _ => 1
  have hKSym : Kᵀ = K := by simp [K, Matrix.transpose_sub, hSym]
  have hKsq : K * K = Matrix.vecMulVec d d + 36 := by
    calc
      K * K = G * G - 12 * G + 36 := by
        dsimp [K]
        noncomm_ring
        norm_num [nsmul_eq_mul]
      _ = _ := by rw [hGram]; abel
  have hXd : x ⬝ᵥ d = 2 * (S.card : ℤ) := by
    change (∑ p, (if p ∈ S then (1 : ℤ) else 0) * d p) = _
    rw [sumIndicator]
    have h : (∑ p ∈ S, d p) = ∑ _p ∈ S, (2 : ℤ) :=
      Finset.sum_congr rfl (fun p hp => hroot p hp)
    rw [h]
    simp [mul_comm]
  have hXx : x ⬝ᵥ x = (S.card : ℤ) := by
    change (∑ p, (if p ∈ S then (1 : ℤ) else 0) * x p) = _
    rw [sumIndicator]
    have h : (∑ p ∈ S, x p) = ∑ _p ∈ S, (1 : ℤ) :=
      Finset.sum_congr rfl (fun p hp => by simp [x, hp])
    rw [h]
    simp
  have hKOne : K *ᵥ ones = fun p => 13 * d p - 6 := by
    ext p
    rw [show K = G - 6 by rfl, Matrix.sub_mulVec]
    simp [Pi.sub_apply, Matrix.mulVec, dotProduct, ones, hrow]
  have hsum : ∑ p, y p = 20 * (S.card : ℤ) := by
    calc
      (∑ p, y p) = ones ⬝ᵥ (K *ᵥ x) := by simp [dotProduct, ones, y]
      _ = x ⬝ᵥ (K *ᵥ ones) := by
        simpa only [hKSym] using Matrix.dotProduct_transpose_mulVec K ones x
      _ = _ := by
        rw [hKOne]
        change (∑ p, (if p ∈ S then (1 : ℤ) else 0) * (13 * d p - 6)) = _
        rw [sumIndicator]
        have h : (∑ p ∈ S, (13 * d p - 6)) = ∑ _p ∈ S, (20 : ℤ) :=
          Finset.sum_congr rfl (fun p hp => by simp [hroot p hp])
        rw [h]
        simp [mul_comm]
  have hsquares : ∑ p, y p ^ 2 = 4 * (S.card : ℤ) * ((S.card : ℤ) + 9) := by
    calc
      (∑ p, y p ^ 2) = y ⬝ᵥ y := by simp [dotProduct, pow_two]
      _ = x ⬝ᵥ (K *ᵥ (K *ᵥ x)) := by
        simpa only [hKSym, y] using (Matrix.dotProduct_transpose_mulVec K x y).symm
      _ = _ := by
        rw [Matrix.mulVec_mulVec, hKsq, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
          Matrix.ofNat_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
          dotProduct_comm d x, hXd, hXx]
        simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring
  have hzero (p) (hp : p ∉ S ∪ H) : y p = 0 := by
    have hpS : p ∉ S := fun hm => hp (Finset.mem_union_left H hm)
    have hGx : (G *ᵥ x) p = 0 := by
      change (∑ q, G p q * (if q ∈ S then (1 : ℤ) else 0)) = 0
      simp only [mul_comm (G p _)]
      rw [sumIndicator]
      exact Finset.sum_eq_zero (fun q hq => hseal p hp q hq)
    change ((G - 6) *ᵥ x) p = 0
    simp [Matrix.sub_mulVec, hGx, x, hpS]
  have hsumS : (∑ p ∈ S ∪ H, y p) = ∑ p, y p :=
    Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => hzero p hp)
  have hsquaresS : (∑ p ∈ S ∪ H, y p ^ 2) = ∑ p, y p ^ 2 :=
    Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => by simp [hzero p hp])
  have hCS := sq_sum_le_card_mul_sum_sq (s := S ∪ H) (f := y)
  rw [hsumS, hsquaresS, hsum, hsquares] at hCS
  have hcard : ((S ∪ H).card : ℤ) ≤ (S.card : ℤ) + (H.card : ℤ) := by
    exact_mod_cast Finset.card_union_le S H
  have hCS' := hCS.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hfac : (4 * (S.card : ℤ)) * (100 * (S.card : ℤ)) ≤
      (4 * (S.card : ℤ)) * (((S.card : ℤ) + (H.card : ℤ)) * ((S.card : ℤ) + 9)) := by
    nlinarith only [hCS']
  have hs : 13 ≤ (S.card : ℤ) := by exact_mod_cast hsmall
  have hpos : 0 < 4 * (S.card : ℤ) := by omega
  exact noSmallCutSizes hs hhigh hmass (le_of_mul_le_mul_left hfac hpos)

end Order12.Deficit20

namespace Order12.Deficit20

private theorem zeroDefectRow {P : Type} [Fintype P]
    (G : Matrix P P ℤ) (d : P → ℤ)
    (hnon : ∀ p q, 0 ≤ G p q) (hrow : ∀ p, ∑ q, G p q = 13 * d p)
    {p : P} (hp : d p = 0) (q : P) : G p q = 0 := by
  have h : ∑ z, G p z = 0 := by simp [hrow p, hp]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hnon p z)).mp h q (Finset.mem_univ q)

end Order12.Deficit20

namespace Order12.Deficit20

set_option maxHeartbeats 40000 in
theorem noSmallRootCutFromSize {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ)
    (hSym : Gᵀ = G) (hGram : G * G = 12 * G + Matrix.vecMulVec d d)
    (hdiag : ∀ p, G p p = d p) (hoff : ∀ p q, p ≠ q → G p q = 0 ∨ G p q = 1)
    (hdef : ∀ p, d p = 0 ∨ 2 ≤ d p)
    (hrow : ∀ p, ∑ q, G p q = 13 * d p)
    (hmass : ∑ p, d p = 260) (hexcess : ∑ p, d p * (d p - 2) = 120)
    (S : Finset P) (hsmall : 13 ≤ S.card) (hroot : ∀ p ∈ S, d p = 2)
    (hhalf : 2 * S.card ≤ (Finset.univ.filter fun p => d p = 2).card)
    (hclosed : ∀ p ∈ S, ∀ q, d q = 2 → G p q = 1 → q ∈ S) : False := by
  classical
  let R := Finset.univ.filter (fun p => d p = 2)
  let H := Finset.univ.filter (fun p => 2 < d p)
  have hd (p) : 0 ≤ d p := by rcases hdef p with h | h <;> omega
  have hnon (p q) : 0 ≤ G p q := by
    by_cases h : p = q
    · subst q
      rw [hdiag]
      exact hd p
    · rcases hoff p q h with h0 | h1 <;> omega
  have hsumR : (∑ p ∈ R, d p) = 2 * (R.card : ℤ) := by
    calc
      (∑ p ∈ R, d p) = ∑ _p ∈ R, (2 : ℤ) :=
        Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2)
      _ = _ := by simp [mul_comm]
  have hsumH : 3 * (H.card : ℤ) ≤ ∑ p ∈ H, d p := by
    calc
      3 * (H.card : ℤ) = ∑ _p ∈ H, (3 : ℤ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun p hp => by
        have := (Finset.mem_filter.mp hp).2
        omega)
  have hdis : Disjoint R H := Finset.disjoint_left.mpr (fun p hr hh => by
    have h1 := (Finset.mem_filter.mp hr).2
    have h2 := (Finset.mem_filter.mp hh).2
    omega)
  have h2R : 2 * (R.card : ℤ) + 3 * (H.card : ℤ) ≤ 260 := by
    have hor : (∑ p ∈ R ∪ H, d p) ≤ ∑ p, d p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hd p)
    rw [Finset.sum_union hdis, hsumR, hmass] at hor
    omega
  have hhmass : 4 * (S.card : ℤ) + 3 * (H.card : ℤ) ≤ 260 := by
    have hsR : 2 * (S.card : ℤ) ≤ (R.card : ℤ) := by exact_mod_cast hhalf
    omega
  have hH : (H.card : ℤ) ≤ 40 := by
    have h3H : 3 * (H.card : ℤ) ≤ 120 := by
      calc
        3 * (H.card : ℤ) = ∑ _p ∈ H, (3 : ℤ) := by simp [mul_comm]
        _ ≤ ∑ p ∈ H, d p * (d p - 2) := by
          apply Finset.sum_le_sum
          intro p hp
          have hh := (Finset.mem_filter.mp hp).2
          have hprod : 0 ≤ (d p - 3) * (d p + 1) := mul_nonneg (by omega) (by omega)
          nlinarith only [hprod]
        _ ≤ ∑ p, d p * (d p - 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro p _ _
          rcases hdef p with hp | hp
          · simp [hp]
          · exact mul_nonneg (hd p) (by omega)
        _ = 120 := hexcess
    omega
  have hseal (p) (hp : p ∉ S ∪ H) (q) (hq : q ∈ S) : G p q = 0 := by
    have hpS : p ∉ S := fun h => hp (Finset.mem_union_left H h)
    have hpH : p ∉ H := fun h => hp (Finset.mem_union_right S h)
    rcases hdef p with hp0 | hp2
    · exact zeroDefectRow G d hnon hrow hp0 q
    · have hpEq : d p = 2 := by
        have hlt : ¬2 < d p := fun h => hpH (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        omega
      have hpq : p ≠ q := by
        intro h
        exact hpS (h.symm ▸ hq)
      rcases hoff p q hpq with h0 | h1
      · exact h0
      · have he : G q p = G p q := by exact congrFun (congrFun hSym p) q
        exact False.elim (hpS (hclosed q hq p hpEq (he.trans h1)))
  exact noSmallGramComponent G d S H hSym hGram hrow hroot hsmall hH hhmass hseal

end Order12.Deficit20

namespace Order12.Deficit20

def rootNeighbors {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ) (p : P) : Finset P :=
  Finset.univ.filter (fun q => q ≠ p ∧ d q = 2 ∧ G p q = 1)

private theorem residualNonnegative {P : Type}
    (G : Matrix P P ℤ) (d : P → ℤ)
    (hdiag : ∀ p, G p p = d p)
    (hoff : ∀ p q, p ≠ q → G p q = 0 ∨ G p q = 1)
    (hdef : ∀ p, d p = 0 ∨ 2 ≤ d p) (p q : P) : 0 ≤ G p q := by
  by_cases he : p = q
  · subst q
    rw [hdiag]
    rcases hdef p with h | h <;> omega
  · rcases hoff p q he with h | h <;> omega

theorem rootsAtLeastSeventy {P : Type} [Fintype P] (d : P → ℤ)
    (hdef : ∀ p, d p = 0 ∨ 2 ≤ d p)
    (hmass : ∑ p, d p = 260) (hexcess : ∑ p, d p * (d p - 2) = 120) :
    70 ≤ (Finset.univ.filter (fun p => d p = 2)).card := by
  have hPoint (p) : d p ≤ d p * (d p - 2) + (if d p = 2 then 2 else 0) := by
    rcases hdef p with h0 | h2
    · simp [h0]
    · by_cases he : d p = 2
      · norm_num [he]
      · simp only [he, if_false, add_zero]
        have hp : 0 ≤ d p * (d p - 3) := mul_nonneg (by omega) (by omega)
        nlinarith only [hp]
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hPoint p)
  rw [Finset.sum_add_distrib, hexcess, hmass, ← Finset.sum_filter] at hSum
  simp only [Finset.sum_const, nsmul_eq_mul] at hSum
  omega

theorem rootNeighborCountLower {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ)
    (hSym : Gᵀ = G)
    (hdiag : ∀ p, G p p = d p)
    (hoff : ∀ p q, p ≠ q → G p q = 0 ∨ G p q = 1)
    (hdef : ∀ p, d p = 0 ∨ 2 ≤ d p)
    (hrow : ∀ p, ∑ q, G p q = 13 * d p)
    (hweighted : ∀ p, ∑ q, G p q * d q = 32 * d p)
    {p : P} (hp : d p = 2) : 12 ≤ (rootNeighbors G d p).card := by
  classical
  let N := rootNeighbors G d p
  have hPoint (q : P) : (3 - d q) * G p q ≤
      (if q = p then 2 else 0) + (if q ∈ N then 1 else 0) := by
    by_cases he : q = p
    · subst q
      simp [N, rootNeighbors, hdiag, hp]
    · by_cases hdq : d q = 2
      · rcases hoff p q (Ne.symm he) with h | h <;>
          simp [N, rootNeighbors, he, hdq, h]
      · have hn : q ∉ N := by simp [N, rootNeighbors, hdq]
        simp only [he, hn, if_false, add_zero]
        rcases hdef q with h0 | h2
        · have hz := zeroDefectRow G d (residualNonnegative G d hdiag hoff hdef) hrow h0 p
          have hEq : G q p = G p q := congrFun (congrFun hSym p) q
          simp [← hEq, hz]
        · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (residualNonnegative G d hdiag hoff hdef p q)
  have hSum : (∑ q, (3 - d q) * G p q) = 14 := by
    calc
      (∑ q, (3 - d q) * G p q) = ∑ q, (3 * G p q - G p q * d q) :=
        Finset.sum_congr rfl (fun q _ => by ring)
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, hweighted, hp]
        norm_num
  have hBound (s : Finset P) :
      (∑ q, ((if q = p then (2 : ℤ) else 0) + (if q ∈ s then (1 : ℤ) else 0))) =
        2 + (s.card : ℤ) := by
    simp [Finset.sum_add_distrib]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hPoint q)
  rw [hSum, hBound] at hh
  change 12 ≤ N.card
  omega

theorem rootCommonNeighborsAtMostFour {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ)
    (hSym : Gᵀ = G) (hGram : G * G = 12 * G + Matrix.vecMulVec d d)
    (hdiag : ∀ p, G p p = d p)
    (hoff : ∀ p q, p ≠ q → G p q = 0 ∨ G p q = 1)
    (hdef : ∀ p, d p = 0 ∨ 2 ≤ d p)
    {p q : P} (hp : d p = 2) (hq : d q = 2) (h0 : G p q = 0) :
    (rootNeighbors G d p ∩ rootNeighbors G d q).card ≤ 4 := by
  classical
  let S := rootNeighbors G d p ∩ rootNeighbors G d q
  have hGramEntry := congrFun (congrFun hGram p) q
  have hScale : ((12 : Matrix P P ℤ) * G) p q = 12 * G p q := by
    simp [Matrix.mul_apply, Matrix.ofNat_apply, ite_mul]
  have hGramEntry' : (∑ r, G p r * G r q) = 4 := by
    change (∑ r, G p r * G r q) = ((12 : Matrix P P ℤ) * G) p q + d p * d q at hGramEntry
    simpa [hScale, h0, hp, hq] using hGramEntry
  have hSum : (S.card : ℤ) ≤ 4 := by
    calc
      (S.card : ℤ) = ∑ _r ∈ S, (1 : ℤ) := by simp
      _ = ∑ r ∈ S, G p r * G r q := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrp := (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2.2.2
        have hrq := (Finset.mem_filter.mp (Finset.mem_inter.mp hr).2).2.2.2
        have he : G r q = G q r := congrFun (congrFun hSym q) r
        rw [he, hrp, hrq]
        norm_num
      _ ≤ ∑ r, G p r * G r q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ =>
          mul_nonneg (residualNonnegative G d hdiag hoff hdef p r)
            (residualNonnegative G d hdiag hoff hdef r q))
      _ = 4 := hGramEntry'
  exact_mod_cast hSum

end Order12.Deficit20

namespace Order12.Deficit20

def residualRootGraph {P : Type} (G : Matrix P P ℤ) (d : P → ℤ)
    (hSym : Gᵀ = G) : SimpleGraph {p : P // d p = 2} where
  Adj p q := p ≠ q ∧ G p.1 q.1 = 1
  symm := by
    constructor
    intro p q h
    have he : G q.1 p.1 = G p.1 q.1 := congrFun (congrFun hSym p.1) q.1
    exact ⟨h.1.symm, he.trans h.2⟩
  loopless := by
    constructor
    intro p h
    exact h.1 rfl

theorem residualRootsPreconnected {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ)
    (hSym : Gᵀ = G) (hGram : G * G = 12 * G + Matrix.vecMulVec d d)
    (hdiag : ∀ p, G p p = d p) (hoff : ∀ p q, p ≠ q → G p q = 0 ∨ G p q = 1)
    (hdef : ∀ p, d p = 0 ∨ 2 ≤ d p)
    (hrow : ∀ p, ∑ q, G p q = 13 * d p)
    (hweighted : ∀ p, ∑ q, G p q * d q = 32 * d p)
    (hmass : ∑ p, d p = 260) (hexcess : ∑ p, d p * (d p - 2) = 120) :
    (residualRootGraph G d hSym).Preconnected := by
  classical
  let R := {p : P // d p = 2}
  let A := residualRootGraph G d hSym
  have hR : Fintype.card R = (Finset.univ.filter (fun p => d p = 2)).card := by
    simpa [R] using (Fintype.card_subtype (fun p : P => d p = 2))
  have hNoClosedHalf (S : Finset R) (hs : S.Nonempty)
      (hhalf : 2 * S.card ≤ Fintype.card R)
      (hclosed : ∀ p ∈ S, ∀ q, A.Adj p q → q ∈ S) : False := by
    let U : Finset P := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hroot (p) (hp : p ∈ U) : d p = 2 := by
      obtain ⟨r, _, hr⟩ := Finset.mem_map.mp hp
      exact hr ▸ r.2
    have hclosedU (p) (hp : p ∈ U) (q) (hq : d q = 2) (hpq : G p q = 1) : q ∈ U := by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hp
      let s : R := ⟨q, hq⟩
      by_cases he : r = s
      · exact Finset.mem_map.mpr ⟨s, he ▸ hr, rfl⟩
      · exact Finset.mem_map.mpr ⟨s, hclosed r hr s ⟨he, hpq⟩, rfl⟩
    have hsize : 13 ≤ U.card := by
      obtain ⟨r, hr⟩ := hs
      have hrU : r.1 ∈ U := Finset.mem_map.mpr ⟨r, hr, rfl⟩
      have hn := rootNeighborCountLower G d hSym hdiag hoff hdef hrow hweighted r.2
      have hsub : rootNeighbors G d r.1 ⊆ U.erase r.1 := by
        intro q hq
        obtain ⟨hneq, hdq, hgq⟩ := (Finset.mem_filter.mp hq).2
        exact Finset.mem_erase.mpr ⟨hneq, hclosedU r.1 hrU q hdq hgq⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hrU] at hc
      omega
    have hhalfU : 2 * U.card ≤ (Finset.univ.filter (fun p => d p = 2)).card := by
      simpa [U, hR] using hhalf
    exact noSmallRootCutFromSize G d hSym hGram hdiag hoff hdef hrow hmass hexcess U
      hsize hroot hhalfU hclosedU
  change A.Preconnected
  intro a b
  by_contra hnr
  let S := Finset.univ.filter (fun p : R => A.Reachable a p)
  let T := Finset.univ \ S
  have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨.nil⟩⟩
  have hb : b ∈ T := by
    apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_univ b, fun hp => hnr (Finset.mem_filter.mp hp).2⟩
  have hclosedS (p) (hp : p ∈ S) (q) (hpq : A.Adj p q) : q ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
    exact (Finset.mem_filter.mp hp).2.trans ⟨.cons hpq .nil⟩
  have hclosedT (p) (hp : p ∈ T) (q) (hpq : A.Adj p q) : q ∈ T := by
    apply Finset.mem_sdiff.mpr
    have hEq : G q.1 p.1 = G p.1 q.1 := congrFun (congrFun hSym p.1) q.1
    have hqp : A.Adj q p := ⟨hpq.1.symm, hEq.trans hpq.2⟩
    exact ⟨Finset.mem_univ q, fun hq =>
      (Finset.mem_sdiff.mp hp).2 (hclosedS q hq p hqp)⟩
  by_cases hs : 2 * S.card ≤ Fintype.card R
  · exact hNoClosedHalf S ⟨a, ha⟩ hs hclosedS
  · have hc : T.card = Fintype.card R - S.card := by
      simp [T, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    exact hNoClosedHalf T ⟨b, hb⟩ (by omega) hclosedT

end Order12.Deficit20


namespace Order12.Deficit20

/-- For a point of defect j, its uncovered neighbors have total excess j(8-j). -/
theorem uncoveredNeighborBudget137 {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ)
    (hDiag : ∀ p, G p p = d p)
    (hRow : ∀ p, ∑ q, G p q = 13 * d p)
    (hWeight : ∀ p, ∑ q, G p q * d q = 32 * d p) (p : P) :
    (∑ q ∈ Finset.univ.erase p, G p q * (d q - 2)) = d p * (8 - d p) := by
  have hAll : (∑ q, G p q * (d q - 2)) = 6 * d p := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hRow p, hWeight p]
    ring
  have hSplit := Finset.add_sum_erase Finset.univ (fun q => G p q * (d q - 2))
    (Finset.mem_univ p)
  rw [hDiag p, hAll] at hSplit
  nlinarith only [hSplit]

theorem maxDefectEight {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ) (hSym : Gᵀ = G)
    (hDiag : ∀ p, G p p = d p)
    (hOff : ∀ p q, p ≠ q → G p q = 0 ∨ G p q = 1)
    (hDef : ∀ p, d p = 0 ∨ 2 ≤ d p)
    (hRow : ∀ p, ∑ q, G p q = 13 * d p)
    (hWeight : ∀ p, ∑ q, G p q * d q = 32 * d p) (p : P) :
    d p ≤ 8 := by
  have hn (q : P) : 0 ≤ G p q * (d q - 2) := by
    rcases hDef q with hq | hq
    · have hz := zeroDefectRow G d (residualNonnegative G d hDiag hOff hDef) hRow hq p
      have hEq : G q p = G p q := congrFun (congrFun hSym p) q
      rw [← hEq, hz, zero_mul]
    · exact mul_nonneg (residualNonnegative G d hDiag hOff hDef p q) (by omega)
  have hb : 0 ≤ ∑ q ∈ Finset.univ.erase p, G p q * (d q - 2) :=
    Finset.sum_nonneg (fun q _ => hn q)
  rw [uncoveredNeighborBudget137 G d hDiag hRow hWeight p] at hb
  by_contra! h
  exact not_le_of_gt (mul_neg_of_pos_of_neg (show 0 < d p by omega)
    (show 8 - d p < 0 by omega)) hb

end Order12.Deficit20
