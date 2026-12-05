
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

end Order12.Deficit20
