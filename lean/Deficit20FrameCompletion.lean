
open Finset Order12.Deficit19
open scoped BigOperators

namespace Order12.Deficit20

/-- A unit axis in the residual frame, aligned with the distinguished vector and
integral on the points, produces a new 13-point block. -/
theorem extendingBlockOfIntegralAxis {P L : Type} [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L]
    (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (x : P → ℝ) (hx : proj B x = x) (hxx : dot x x = 1)
    (hxv : dot (vVec B) x = 1)
    (c : P → ℤ) (hc : ∀ p, (c p : ℝ) = dot (uVec B p) x) :
    ∃ N : Finset P, N.card = 13 ∧ ∀ l, (N ∩ B l).card = 1 := by
  classical
  have hPoint (p : P) : dot (uVec B p) x = T x p := by
    dsimp [uVec]
    rw [proj_symm, hx, T_symm]
    unfold basisE
    rw [dot_basis_left]
  have hSumX : ∑ p, x p = 1 := by
    unfold vVec at hxv
    rw [proj_symm, hx] at hxv
    simpa [dot] using hxv
  have hCardR : (∑ p, (c p : ℝ)) = 13 := by
    simp_rw [hc, hPoint]
    rw [T_sum hp, hSumX, mul_one]
  have hCard : (∑ p, c p) = 13 := by exact_mod_cast hCardR
  have hSqR : (∑ p, (c p : ℝ) ^ 2) = 13 := by
    simp_rw [hc]
    rw [frame_identity B hp x hx, hxx, hxv] <;> norm_num
  have hSq : (∑ p, c p ^ 2) = 13 := by exact_mod_cast hSqR
  have hMeet (l : L) : (∑ p ∈ B l, c p) = 1 := by
    have hReal : (∑ p ∈ B l, (c p : ℝ)) = 1 := by
      simp_rw [hc]
      rw [← dot_sum_left, sum_uVec_block B hp hsize hmeet, hxv]
    exact_mod_cast hReal
  let blocks : Finset (Finset P) := univ.image B
  obtain ⟨N, hN, _, hIntersect⟩ := existsExtendingBlock blocks c hCard (hSq.trans hCard.symm)
    (fun _ h => by
      obtain ⟨l, _, rfl⟩ := mem_image.mp h
      exact hMeet l)
  exact ⟨N, hN, fun l => by
    rw [inter_comm]
    exact hIntersect (B l) (mem_image.mpr ⟨l, mem_univ l, rfl⟩)⟩



/-- The same half-integral obstruction applies to any family of axes satisfying
the frame and block sums. This covers the odd-walk and reflected coordinates. -/
theorem integralCoordinatesOfFrame137 {P L V : Type} [Fintype P] [Fintype L] [Fintype V]
    [DecidableEq P] [DecidableEq L]
    (B : L → Finset P) (coord : P → V → ℝ)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (hDef : ∀ p, defic B p = 0 ∨ 2 ≤ defic B p)
    (hMass : ∑ p, defic B p = 260)
    (hExcess : ∑ p, defic B p * (defic B p - 2) = 120)
    (hm : 13 ≤ Fintype.card V)
    (hBessel : ∀ p, ∑ i, coord p i ^ 2 ≤ (defic B p : ℝ))
    (hSquares : ∀ i, ∑ p, coord p i ^ 2 = 13)
    (hBlockSums : ∀ l i, ∑ p ∈ B l, coord p i = 1)
    (hRootEnergy : ∀ p, defic B p = 2 → ∑ i, coord p i ^ 2 = 2)
    (hDich : ∀ p, (∀ i, ∃ k : ℤ, coord p i = (k : ℝ)) ∨
      (∀ i, ∃ k : ℤ, coord p i = (k : ℝ) + 1 / 2)) :
    ∀ p i, ∃ k : ℤ, coord p i = (k : ℝ) := by
  classical
  let H := univ.filter (fun p => ¬ ∀ i, ∃ k : ℤ, coord p i = (k : ℝ))
  have hNone : H = ∅ := by
    by_contra hNon
    have hNonempty := Finset.nonempty_iff_ne_empty.mpr hNon
    let d := defic B
    obtain ⟨p₀, hp₀, hMin⟩ := Finset.exists_min_image H d hNonempty
    let j := d p₀
    let R := univ.filter (fun p => d p = 2)
    obtain ⟨i₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hHalf (p) (hp : p ∈ H) : ∀ i, ∃ k : ℤ, coord p i = (k : ℝ) + 1 / 2 :=
      (hDich p).resolve_left (mem_filter.mp hp).2
    have hHalfSq (p) (hp : p ∈ H) : (Fintype.card V : ℝ) / 4 ≤ ∑ i, coord p i ^ 2 := by
      have hi (i : V) : (1 / 4 : ℝ) ≤ coord p i ^ 2 := by
        obtain ⟨k, hk⟩ := hHalf p hp i
        have hZ : (1 : ℤ) ≤ (2 * k + 1) ^ 2 := by
          rcases le_or_gt 0 k with h | h
          · have hh : 0 ≤ k * k := mul_self_nonneg k
            nlinarith only [h, hh]
          · have hh : 0 ≤ (k + 1) * (k + 1) := mul_self_nonneg (k + 1)
            have hk' : k ≤ -1 := by omega
            nlinarith only [hk', hh]
        have hReal : (1 : ℝ) ≤ ((2 : ℝ) * (k : ℝ) + 1) ^ 2 := by exact_mod_cast hZ
        rw [hk]
        nlinarith only [hReal]
      have ha := sum_le_sum (s := (univ : Finset V)) (fun i _ => hi i)
      simpa [sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm] using ha
    have hFour (p) (hp : p ∈ H) : (Fintype.card V : ℤ) ≤ 4 * d p := by
      have hr : (Fintype.card V : ℝ) ≤ 4 * (d p : ℝ) := by
        linarith only [hHalfSq p hp, hBessel p]
      exact_mod_cast hr
    have hDisjoint : Disjoint H R := Finset.disjoint_left.mpr (fun p hp hpr => by
      have he := (mem_filter.mp hpr).2
      have hb := hFour p hp
      omega)
    have hNeed : 14 - j ≤ (H.card : ℤ) := by
      let D := univ.filter (fun l => p₀ ∈ B l)
      have hMember (l) (hl : l ∈ D) : p₀ ∈ B l := (mem_filter.mp hl).2
      have hOther (l) (hl : l ∈ D) : ∃ p ∈ H.erase p₀, p ∈ B l := by
        by_contra hNo
        have hInt (p) (hp : p ∈ (B l).erase p₀) : ∃ k : ℤ, coord p i₀ = (k : ℝ) := by
          have hNot : p ∉ H := by
            intro hpH
            exact hNo ⟨p, mem_erase.mpr ⟨(mem_erase.mp hp).1, hpH⟩, (mem_erase.mp hp).2⟩
          have hAll : ∀ i, ∃ k : ℤ, coord p i = (k : ℝ) := by
            by_contra hn
            exact hNot (mem_filter.mpr ⟨mem_univ _, hn⟩)
          exact hAll i₀
        obtain ⟨k, hk⟩ := hHalf p₀ hp₀ i₀
        let val (p : P) : ℤ := if h : p ∈ (B l).erase p₀ then (hInt p h).choose else 0
        have hSum : ∑ p ∈ (B l).erase p₀, coord p i₀ =
             ((∑ p ∈ (B l).erase p₀, val p : ℤ) : ℝ) := by
          rw [Int.cast_sum]
          apply sum_congr rfl
          intro p hp
          change coord p i₀ = ((if h : p ∈ (B l).erase p₀ then (hInt p h).choose else 0 : ℤ) : ℝ)
          rw [dif_pos hp]
          exact (hInt p hp).choose_spec
        have hOne := hBlockSums l i₀
        rw [← add_sum_erase _ _ (hMember l hl), hk, hSum] at hOne
        let K : ℤ := ∑ p ∈ (B l).erase p₀, val p
        change (k : ℝ) + 1 / 2 + (K : ℝ) = 1 at hOne
        have he : 2 * ((k : ℝ) + (K : ℝ)) + 1 = 2 := by linarith only [hOne]
        have heZ : 2 * (k + K) + 1 = 2 := by exact_mod_cast he
        omega
      let pick (l : L) : P := if h : l ∈ D then (hOther l h).choose else p₀
      have hPick (l) (hl : l ∈ D) : pick l ∈ H.erase p₀ ∧ pick l ∈ B l := by
        simpa [pick, hl] using (hOther l hl).choose_spec
      have hInj : Set.InjOn pick D := by
        intro l hl n hn hEq
        by_contra hNe
        have hP := hPick l hl
        have hQ := hPick n hn
        have hOne := card_eq_one_iff_existsUnique.mp (hmeet l n hNe)
        exact (mem_erase.mp hP.1).1 (hOne.unique
          (mem_inter.mpr ⟨hP.2, hEq.symm ▸ hQ.2⟩)
          (mem_inter.mpr ⟨hMember l hl, hMember n hn⟩))
      have hImage : D.image pick ⊆ H.erase p₀ := by
        intro p hp
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hp
        exact (hPick l hl).1
      have hCard := card_le_card hImage
      rw [card_image_of_injOn hInj, card_erase_of_mem hp₀] at hCard
      have hdCard : (D.card : ℤ) = 13 - j := by dsimp [D, j, d, defic, deg]; ring
      have hPos := card_pos.mpr hNonempty
      omega
    have hEnergy : (H.card : ℤ) * (Fintype.card V : ℤ) + 8 * (R.card : ℤ) ≤
        52 * (Fintype.card V : ℤ) := by
      have hTotal : ∑ p : P, ∑ i : V, coord p i ^ 2 = 13 * (Fintype.card V : ℝ) := by
        rw [sum_comm]
        simp_rw [hSquares, sum_const, card_univ, nsmul_eq_mul]
        ring
      have hR : ∑ p ∈ R, ∑ i : V, coord p i ^ 2 = 2 * (R.card : ℝ) := by
        rw [sum_congr rfl (fun p hp => hRootEnergy p (mem_filter.mp hp).2)]
        simp [R, d, sum_const, nsmul_eq_mul, mul_comm]
      have hH : (H.card : ℝ) * ((Fintype.card V : ℝ) / 4) ≤ ∑ p ∈ H, ∑ i : V, coord p i ^ 2 := by
        calc
          _ = ∑ _p ∈ H, (Fintype.card V : ℝ) / 4 := by simp [sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum hHalfSq
      have hUnion : ∑ p ∈ H ∪ R, ∑ i : V, coord p i ^ 2 ≤ ∑ p : P, ∑ i : V, coord p i ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => sum_nonneg fun i _ => sq_nonneg _)
      rw [sum_union hDisjoint, hTotal, hR] at hUnion
      have hr : (H.card : ℝ) * (Fintype.card V : ℝ) + 8 * (R.card : ℝ) ≤
          52 * (Fintype.card V : ℝ) := by linarith only [hUnion, hH]
      exact_mod_cast hr
    have hj : j ≤ 13 := by dsimp [j, d, defic]; omega
    exact halfIntegralBudgetContradiction d H (Fintype.card V : ℤ) j hDef hMass hExcess
      (by exact_mod_cast hm) hj (hFour p₀ hp₀) hNeed hMin hEnergy
  intro p i
  by_contra hNo
  have hH : p ∈ H := mem_filter.mpr ⟨mem_univ _, fun h => hNo (h i)⟩
  simp [hNone] at hH

end Order12.Deficit20
