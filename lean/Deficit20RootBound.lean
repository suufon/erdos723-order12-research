import Mathlib

open scoped BigOperators Matrix

namespace Order12.Deficit20

theorem affineTwoDistanceBound {R K : Type} [Fintype R] [Fintype K]
    (a b : R → K → ℝ) (v : K → ℝ)
    (hdiag : ∀ i, a i ⬝ᵥ b i = 2)
    (hoff : ∀ i j, i ≠ j → a i ⬝ᵥ b j = 0 ∨ a i ⬝ᵥ b j = 1)
    (hcommon : ∀ j, v ⬝ᵥ b j = 2) :
    Fintype.card R ≤ (Fintype.card K + 1).choose 2 := by
  classical
  let A (i : R) : Matrix K K ℝ :=
    Matrix.vecMulVec (a i) (a i) -
      (1 / 4 : ℝ) • (Matrix.vecMulVec (a i) v + Matrix.vecMulVec v (a i))
  have hSym (i : R) (x y : K) : A i x y = A i y x := by
    simp [A, Matrix.vecMulVec_apply]
    ring
  let phi (i : R) : Sym2 K → ℝ := Sym2.lift ⟨A i, hSym i⟩
  have hEval (i j : R) : b j ⬝ᵥ (A i *ᵥ b j) = if i = j then 2 else 0 := by
    have hp : b j ⬝ᵥ (A i *ᵥ b j) = (a i ⬝ᵥ b j) * ((a i ⬝ᵥ b j) - 1) := by
      simp only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [dotProduct_comm (b j) (a i), dotProduct_comm (b j) v, hcommon j]
      ring
    rw [hp]
    by_cases hij : i = j
    · subst j
      norm_num [hdiag i]
    · rcases hoff i j hij with hh | hh <;> norm_num [hij, hh]
  have hind : LinearIndependent ℝ phi := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hz : ∑ i, c i • A i = 0 := by
      ext x y
      have hAt := congrFun hc s(x, y)
      simpa [phi, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hAt
    let eval : Matrix K K ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => b j ⬝ᵥ (M *ᵥ b j)
        map_add' := by intro M N; simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := by
          intro k M
          simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hs : (∑ i, c i * (if i = j then 2 else 0)) = 0 := by
      have h := congrArg eval hz
      rw [map_sum, map_zero] at h
      simpa [map_smul, eval, hEval, smul_eq_mul] using h
    have hterm (i : R) : c i * (if i = j then (2 : ℝ) else 0) =
        if i = j then c j * 2 else 0 := by
      by_cases hi : i = j
      · subst i
        simp
      · simp [hi]
    simp_rw [hterm] at hs
    simpa using hs
  have hCard : Fintype.card R ≤ Fintype.card (Sym2 K) := by
    simpa [Module.finrank_pi] using hind.fintype_card_le_finrank
  have hSymCard : Fintype.card (Sym2 K) = (Fintype.card K + 1).choose 2 := by
    simpa using (Finset.card_sym2 (Finset.univ : Finset K))
  exact hCard.trans_eq hSymCard

theorem affineRootCoordinatesAtLeastTwelve {R K : Type} [Fintype R] [Fintype K]
    (a b : R → K → ℝ) (v : K → ℝ)
    (hdiag : ∀ i, a i ⬝ᵥ b i = 2)
    (hoff : ∀ i j, i ≠ j → a i ⬝ᵥ b j = 0 ∨ a i ⬝ᵥ b j = 1)
    (hcommon : ∀ j, v ⬝ᵥ b j = 2) (h70 : 70 ≤ Fintype.card R) :
    12 ≤ Fintype.card K := by
  by_contra! h
  have hm : Fintype.card K + 1 ≤ 12 := by omega
  have hb := affineTwoDistanceBound a b v hdiag hoff hcommon
  have hc := Nat.choose_le_choose 2 hm
  have h66 : Nat.choose 12 2 = 66 := by decide
  rw [h66] at hc
  omega

end Order12.Deficit20

namespace Order12.Deficit20

theorem affineRootSpanRankAtLeastTwelve {R P : Type} [Fintype R] [Fintype P]
    (u : R → P → ℝ) (v : P → ℝ)
    (hdiag : ∀ i, u i ⬝ᵥ u i = 2)
    (hoff : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0 ∨ u i ⬝ᵥ u j = 1)
    (hcommon : ∀ j, v ⬝ᵥ u j = 2) (h70 : 70 ≤ Fintype.card R) :
    12 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := by
  classical
  let W := Submodule.span ℝ (Set.range u)
  let basis := Module.finBasis ℝ W
  let lift (i : R) : W := ⟨u i, Submodule.subset_span (Set.mem_range_self i)⟩
  let b (i : R) (k : Fin (Module.finrank ℝ W)) : ℝ := basis.repr (lift i) k
  have hExpand (i : R) : (∑ k, b i k • (basis k : P → ℝ)) = u i := by
    have h := congrArg W.subtype (basis.sum_repr (lift i))
    simpa only [map_sum, map_smul, Submodule.subtype_apply, b, lift] using h
  have hEval (z : P → ℝ) (j : R) :
      (fun k => z ⬝ᵥ (basis k : P → ℝ)) ⬝ᵥ b j = z ⬝ᵥ u j := by
    rw [← hExpand j]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro k _
    ring
  let a (i : R) (k : Fin (Module.finrank ℝ W)) : ℝ := u i ⬝ᵥ (basis k : P → ℝ)
  let w (k : Fin (Module.finrank ℝ W)) : ℝ := v ⬝ᵥ (basis k : P → ℝ)
  have ht := affineRootCoordinatesAtLeastTwelve a b w
    (fun i => (hEval (u i) i).trans (hdiag i))
    (fun i j h => by simpa only [a, hEval (u i) j] using hoff i j h)
    (fun j => (hEval v j).trans (hcommon j)) h70
  simpa [W] using ht

end Order12.Deficit20
