import Mathlib

open scoped BigOperators

namespace Order12.Completion

theorem intersectionsEqOne {n : Nat} (m : Fin n → Nat)
    (hmod : ∀ i, m i % 3 = 1)
    (hsum : ∑ i, m i = n) : ∀ i, m i = 1 := by
  have hmin (i : Fin n) : 1 ≤ m i := by
    have hi := hmod i
    omega
  have heq : ∑ _i : Fin n, (1 : Nat) = ∑ i, m i := by simp [hsum]
  have hall := (Finset.sum_eq_sum_iff_of_le (fun i _ => hmin i)).mp heq
  intro i
  exact (hall i (Finset.mem_univ i)).symm

theorem candidateOrthogonalForced {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (B : LinearMap.BilinForm (ZMod 3) V) {U D : Submodule (ZMod 3) V}
    (hUD : U ≤ D) (hUU : B.orthogonal U ≤ U) :
    B.orthogonal D ≤ U := by
  intro x hx
  apply hUU
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
  intro y hy
  exact hx y (hUD hy)

end Order12.Completion
