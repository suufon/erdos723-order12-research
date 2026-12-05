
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
    simpa [vVec, proj_symm, hx, dot] using hxv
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

end Order12.Deficit20
