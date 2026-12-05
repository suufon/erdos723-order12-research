import Mathlib

open scoped BigOperators

namespace Order12.Deficit20

theorem integerColumnBinary {P : Type} [Fintype P]
    (c : P → ℤ) (hsq : ∑ p, c p ^ 2 = ∑ p, c p) (p : P) :
    c p = 0 ∨ c p = 1 := by
  classical
  have hnon (q : P) : 0 ≤ c q ^ 2 - c q := by
    have hmul : 0 ≤ c q * (c q - 1) := by
      by_cases hq : c q ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos hq (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith only [hmul]
  have hsum : ∑ q, (c q ^ 2 - c q) = 0 := by simp [Finset.sum_sub_distrib, hsq]
  have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hnon q)).mp hsum p
    (Finset.mem_univ p)
  have hz : c p * (c p - 1) = 0 := by nlinarith only [hp]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem existsExtendingBlock {P : Type} [Fintype P] [DecidableEq P]
    (blocks : Finset (Finset P)) (c : P → ℤ)
    (hcard : ∑ p, c p = 13) (hsq : ∑ p, c p ^ 2 = ∑ p, c p)
    (hmeet : ∀ L ∈ blocks, ∑ p ∈ L, c p = 1) :
    ∃ T : Finset P, T.card = 13 ∧ T ∉ blocks ∧
      ∀ L ∈ blocks, (L ∩ T).card = 1 := by
  classical
  let T := Finset.univ.filter (fun p => c p = 1)
  have hsum (L : Finset P) :
      (∑ p ∈ L, c p) = (L.filter (fun p => c p = 1)).card := by
    calc
      (∑ p ∈ L, c p) = ∑ p ∈ L, if c p = 1 then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rcases integerColumnBinary c hsq p with hp | hp <;> simp [hp]
      _ = ((L.filter (fun p => c p = 1)).card : ℤ) := by
        rw [← Finset.sum_filter]
        simp
  have hT : T.card = 13 := by
    have ht := (hsum Finset.univ).symm.trans hcard
    exact_mod_cast ht
  have hLT (L : Finset P) (hL : L ∈ blocks) : (L ∩ T).card = 1 := by
    have hl := (hsum L).symm.trans (hmeet L hL)
    have hfilter : L ∩ T = L.filter (fun p => c p = 1) := by
      ext p
      simp [T]
    rw [hfilter]
    exact_mod_cast hl
  refine ⟨T, hT, ?_, hLT⟩
  intro h
  have hOne : T.card = 1 := by simpa using hLT T h
  omega

end Order12.Deficit20

namespace Order12.Deficit20.Reflection

theorem integerParityFromSquares {e t : ℤ}
    (hs : e * e ≡ t * t [ZMOD 4]) : e ≡ t [ZMOD 2] := by
  have hs' : ((e % 4) * (e % 4)) % 4 = ((t % 4) * (t % 4)) % 4 := by
    exact ((Int.mod_modEq e 4).mul (Int.mod_modEq e 4)).trans
      (hs.trans (((Int.mod_modEq t 4).mul (Int.mod_modEq t 4)).symm))
  change e % 2 = t % 2
  have he0 := Int.emod_nonneg e (by decide : (4 : ℤ) ≠ 0)
  have he4 := Int.emod_lt_of_pos e (by decide : 0 < (4 : ℤ))
  have ht0 := Int.emod_nonneg t (by decide : (4 : ℤ) ≠ 0)
  have ht4 := Int.emod_lt_of_pos t (by decide : 0 < (4 : ℤ))
  interval_cases he : e % 4 <;> interval_cases ht : t % 4 <;>
    norm_num [he, ht] at hs' <;> omega

theorem halfIntegralShift {p e t : ℤ} (hp : p = 5 ∨ p = 7 ∨ p = 11)
    (hs : e * e ≡ t * t [ZMOD 4]) (hmod : e ≡ t [ZMOD p]) :
    ∃ k : ℤ, ((e : ℝ) - (t : ℝ)) / (4 * (p : ℝ)) = (k : ℝ) / 2 := by
  have hcop : (2 : ℤ).natAbs.Coprime p.natAbs := by
    rcases hp with rfl | rfl | rfl <;> decide
  have hcongr := (Int.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨(integerParityFromSquares hs).symm, hmod.symm⟩
  obtain ⟨k, hk⟩ := hcongr.dvd
  have hkR : (e : ℝ) - (t : ℝ) = (2 * (p : ℝ)) * (k : ℝ) := by exact_mod_cast hk
  have hpR : (p : ℝ) ≠ 0 := by rcases hp with rfl | rfl | rfl <;> norm_num
  refine ⟨k, ?_⟩
  rw [hkR]
  field_simp
  ring

theorem uniformHalfCoordinates {ι : Type} (A s : ι → ℤ) (k : ℤ)
    (hs : ∀ i, s i % 2 = 1) :
    (∃ z : ι → ℤ, ∀ i, (A i : ℝ) + ((k : ℝ) / 2) * (s i : ℝ) = (z i : ℝ)) ∨
    (∃ z : ι → ℤ, ∀ i, (A i : ℝ) + ((k : ℝ) / 2) * (s i : ℝ) = (z i : ℝ) + 1 / 2) := by
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · left
    refine ⟨fun i => A i + (k / 2) * s i, ?_⟩
    intro i
    have hkZ : k = 2 * (k / 2) := by omega
    have hkR : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast hkZ
    push_cast
    rw [hkR]
    ring
  · right
    refine ⟨fun i => A i + (k / 2) * s i + s i / 2, ?_⟩
    intro i
    have hsi := hs i
    have hkZ : k = 2 * (k / 2) + 1 := by omega
    have hsZ : s i = 2 * (s i / 2) + 1 := by omega
    have hkR : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hkZ
    have hsR : (s i : ℝ) = 2 * ((s i / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hsZ
    push_cast
    rw [hkR, hsR]
    ring

end Order12.Deficit20.Reflection
