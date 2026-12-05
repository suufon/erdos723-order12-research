
import Mathlib

namespace Order12.Deficit20

/-- Extend a subspace isometry when the ambient real inner-product spaces have equal dimension. -/
theorem existsExtendingIsometry {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (S : Submodule ℝ E) (f : S →ₗᵢ[ℝ] F)
    (hDim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ e : E ≃ₗᵢ[ℝ] F, ∀ x : S, e x.1 = f x := by
  let a := ((stdOrthonormalBasis ℝ E).reindex (finCongr hDim)).repr
  let b := (stdOrthonormalBasis ℝ F).repr
  let i : E ≃ₗᵢ[ℝ] F := a.trans b.symm
  let g : S →ₗᵢ[ℝ] E := i.symm.toLinearIsometry.comp f
  let e : E ≃ₗᵢ[ℝ] E := g.extend.toLinearIsometryEquiv rfl
  refine ⟨e.trans i, fun x => ?_⟩
  change i (g.extend x.1) = f x
  rw [LinearIsometry.extend_apply]
  exact i.apply_symm_apply (f x)



/-- Families with the same Gram matrix in equal-dimensional real inner-product
spaces match under a linear isometry of the ambient spaces. -/
theorem isometryEquivOfEqualGram {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (a : ι → E) (b : ι → F)
    (hDim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hGram : ∀ i j, inner ℝ (a i) (a j) = inner ℝ (b i) (b j)) :
    ∃ e : E ≃ₗᵢ[ℝ] F, ∀ i, e (a i) = b i := by
  classical
  let pair (i : ι) : E × F := (a i, b i)
  let S := Submodule.span ℝ (Set.range pair)
  let pr₁ : S →ₗ[ℝ] E := (LinearMap.fst ℝ E F).comp S.subtype
  let pr₂ : S →ₗ[ℝ] F := (LinearMap.snd ℝ E F).comp S.subtype
  have hNorm (x : S) : ‖pr₁ x‖ = ‖pr₂ x‖ := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
    have ha : (∑ i, c i • a i) = pr₁ x := by
      simpa [pair, pr₁, map_sum] using congrArg (LinearMap.fst ℝ E F) hc
    have hb : (∑ i, c i • b i) = pr₂ x := by
      simpa [pair, pr₂, map_sum] using congrArg (LinearMap.snd ℝ E F) hc
    have hEq : inner ℝ (∑ i, c i • a i) (∑ i, c i • a i) =
        inner ℝ (∑ i, c i • b i) (∑ i, c i • b i) := by
      simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hGram]
    rw [ha, hb, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hEq
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hEq
  have hInj : Function.Injective pr₁ := by
    intro x y h
    have ha : pr₁ (x - y) = 0 := by rw [map_sub, h, sub_self]
    have hb : pr₂ (x - y) = 0 := by
      apply norm_eq_zero.mp
      rw [← hNorm (x - y), ha, norm_zero]
    have hzero : x - y = 0 := by
      apply Subtype.ext
      exact Prod.ext ha hb
    exact sub_eq_zero.mp hzero
  let toRange : S ≃ₗ[ℝ] LinearMap.range pr₁ := LinearEquiv.ofInjective pr₁ hInj
  let L : LinearMap.range pr₁ →ₗᵢ[ℝ] F :=
    { toLinearMap := pr₂.comp toRange.symm.toLinearMap
      norm_map' := fun x => by
        change ‖pr₂ (toRange.symm x)‖ = ‖x.1‖
        rw [← hNorm]
        exact congrArg norm (congrArg Subtype.val (toRange.apply_symm_apply x)) }
  obtain ⟨e, he⟩ := existsExtendingIsometry (LinearMap.range pr₁) L hDim
  refine ⟨e, fun i => ?_⟩
  let x : S := ⟨pair i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hi := he (toRange x)
  change e (a i) = pr₂ (toRange.symm (toRange x)) at hi
  rw [toRange.symm_apply_apply] at hi
  exact hi

end Order12.Deficit20
