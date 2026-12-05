
open Finset Order12.Deficit19
open scoped BigOperators Matrix

namespace Order12.Deficit20

def defectCount {P : Type} [Fintype P] (d : P → ℤ) (j : ℤ) : ℕ :=
  (univ.filter (fun p => d p = j)).card

private theorem sumDefectIndicator {P : Type} [Fintype P]
    (d : P → ℤ) (j k : ℤ) :
    (∑ p, if d p = j then k else 0) = k * (defectCount d j : ℤ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_comm _ _

/-- The defect mass and excess, split by the only possible point defects. -/
theorem defectProfileEquations {P : Type} [Fintype P] (d : P → ℤ)
    (hDef : ∀ p, d p = 0 ∨ 2 ≤ d p) (hMax : ∀ p, d p ≤ 8)
    (hMass : ∑ p, d p = 260) (hExcess : ∑ p, d p * (d p - 2) = 120) :
    let n := defectCount d
    2 * n 2 = 140 + 4 * n 4 + 10 * n 5 + 18 * n 6 + 28 * n 7 + 40 * n 8 ∧
    3 * n 3 + 8 * n 4 + 15 * n 5 + 24 * n 6 + 35 * n 7 + 48 * n 8 = 120 := by
  let n := defectCount d
  have hM (p : P) : d p = (if d p = 2 then 2 else 0) + (if d p = 3 then 3 else 0) +
      (if d p = 4 then 4 else 0) + (if d p = 5 then 5 else 0) +
      (if d p = 6 then 6 else 0) + (if d p = 7 then 7 else 0) +
      (if d p = 8 then 8 else 0) := by
    have hu := hMax p
    rcases hDef p with h | h
    · norm_num [h]
    · interval_cases hp : d p <;> norm_num [hp]
  have hE (p : P) : d p * (d p - 2) =
      (if d p = 3 then 3 else 0) + (if d p = 4 then 8 else 0) +
      (if d p = 5 then 15 else 0) + (if d p = 6 then 24 else 0) +
      (if d p = 7 then 35 else 0) + (if d p = 8 then 48 else 0) := by
    have hu := hMax p
    rcases hDef p with h | h
    · norm_num [h]
    · interval_cases hp : d p <;> norm_num [hp]
  have hm := sum_congr rfl (fun p (_ : p ∈ univ) => hM p)
  simp_rw [Finset.sum_add_distrib, sumDefectIndicator, hMass] at hm
  have he := sum_congr rfl (fun p (_ : p ∈ univ) => hE p)
  simp_rw [Finset.sum_add_distrib, sumDefectIndicator, hExcess] at he
  change 2 * n 2 = 140 + 4 * n 4 + 10 * n 5 + 18 * n 6 + 28 * n 7 + 40 * n 8 ∧
    3 * n 3 + 8 * n 4 + 15 * n 5 + 24 * n 6 + 35 * n 7 + 48 * n 8 = 120
  dsimp [n]
  omega

/-- A root has at most twelve other roots as neighbors, plus the global
budget of defects above three. The endpoint sum of its modeled edge adds two. -/
theorem rootNeighborCountUpper {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ) (hSym : Gᵀ = G)
    (hDiag : ∀ p, G p p = d p)
    (hOff : ∀ p q, p ≠ q → G p q = 0 ∨ G p q = 1)
    (hDef : ∀ p, d p = 0 ∨ 2 ≤ d p) (hMax : ∀ p, d p ≤ 8)
    (hRow : ∀ p, ∑ q, G p q = 13 * d p)
    (hWeight : ∀ p, ∑ q, G p q * d q = 32 * d p)
    {p : P} (hp : d p = 2) :
    (rootNeighbors G d p).card ≤ 12 + defectCount d 4 + 2 * defectCount d 5 +
      3 * defectCount d 6 + 4 * defectCount d 7 + 5 * defectCount d 8 := by
  classical
  let X (q : P) := (if d q = 4 then (1 : ℤ) else 0) + (if d q = 5 then 2 else 0) +
    (if d q = 6 then 3 else 0) + (if d q = 7 then 4 else 0) + (if d q = 8 then 5 else 0)
  let N := rootNeighbors G d p
  have hq (q : P) : (if q ∈ N then (1 : ℤ) else 0) ≤
      (3 - d q) * G p q - (if q = p then 2 else 0) + X q := by
    by_cases he : q = p
    · subst q
      norm_num [N, rootNeighbors, hDiag, hp, X]
    · rcases hDef q with hd | hd
      · have hz := zeroDefectRow G d (residualNonnegative G d hDiag hOff hDef) hRow hd p
        have hs : G q p = G p q := congrFun (congrFun hSym p) q
        simp [N, rootNeighbors, ← hs, hz, he, hd, X]
      · have hq8 := hMax q
        rcases hOff p q (Ne.symm he) with hg | hg <;>
          interval_cases hD : d q <;> norm_num [N, rootNeighbors, he, hD, hg, X]
  have hSum : (∑ q, (3 - d q) * G p q) = 14 := by
    calc
      (∑ q, (3 - d q) * G p q) = ∑ q, (3 * G p q - G p q * d q) :=
        sum_congr rfl (fun q _ => by ring)
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hRow, hWeight, hp]; norm_num
  have hT := sum_le_sum (s := (univ : Finset P)) (fun q _ => hq q)
  simp_rw [sum_add_distrib, sum_sub_distrib, X, sumDefectIndicator, hSum, sum_boole] at hT
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, sum_ite_eq', mem_univ, if_true] at hT
  change N.card ≤ _
  omega



/-- The number of root edges incident to a coordinate is at most thirteen. -/
theorem modelCoordinateDegreeLeThirteen {P L V : Type} [Fintype P] [Fintype L] [Fintype V]
    [DecidableEq P] [DecidableEq L] [DecidableEq V]
    (B : L → Finset P) (hp : Fintype.card P = 157)
    (j : V ↪ Fin 20) (e1 e2 : BlockRoot B → V) (hne : ∀ p, e1 p ≠ e2 p)
    (E : Fin 20 → P → ℝ) (hProj : ∀ i, proj B (E i) = E i)
    (hOrth : ∀ i k, dot (E i) (E k) = if i = k then 1 else 0)
    (hOne : ∀ i, dot (vVec B) (E i) = 1)
    (hRoot : ∀ p : BlockRoot B, uVec B p.1 = E (j (e1 p)) + E (j (e2 p)))
    (i : V) :
    ((univ : Finset (BlockRoot B)).filter (fun p => e1 p = i ∨ e2 p = i)).card ≤ 13 := by
  classical
  let S := (univ : Finset (BlockRoot B)).filter (fun p => e1 p = i ∨ e2 p = i)
  let val : BlockRoot B ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
  let sqCoord (p : P) := dot (uVec B p) (E (j i)) ^ 2
  have hEach (p : BlockRoot B) (hp : p ∈ S) : sqCoord p.1 = 1 := by
    dsimp [sqCoord]
    rw [hRoot p, dot_add_left, hOrth, hOrth]
    change ((if j (e1 p) = j i then (1 : ℝ) else 0) +
      (if j (e2 p) = j i then 1 else 0)) ^ 2 = 1
    simp only [j.injective.eq_iff]
    rcases (mem_filter.mp hp).2 with h | h
    · have h' : e2 p ≠ i := fun he => hne p (h.trans he.symm)
      simp [h, h']
    · have h' : e1 p ≠ i := fun he => hne p (he.trans h.symm)
      simp [h, h']
  have hs : (S.card : ℝ) = ∑ p ∈ S.map val, sqCoord p := by
    rw [sum_map]
    rw [sum_congr rfl (fun p hp => hEach p hp)]
    simp
  have hTotal : ∑ p : P, sqCoord p = 13 := by
    dsimp [sqCoord]
    rw [frame_identity B hp (E (j i)) (hProj (j i)), hOrth, hOne]
    norm_num
  have hle : (S.card : ℝ) ≤ 13 := by
    rw [hs, ← hTotal]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact_mod_cast hle

end Order12.Deficit20
