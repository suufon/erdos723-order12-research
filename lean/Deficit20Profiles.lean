import Mathlib

namespace Order12.Deficit20

theorem rootCountLowerBound {r n3 n4 n5 n6 n7 n8 : ℤ}
    (hn4 : 0 ≤ n4) (hn5 : 0 ≤ n5) (hn6 : 0 ≤ n6)
    (hn7 : 0 ≤ n7) (hn8 : 0 ≤ n8)
    (hmass : 2 * r + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8 = 260)
    (hexcess : 3 * n3 + 8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8 = 120) :
    70 ≤ r := by omega

theorem rootDegreeLowerBound {roots high excess : ℤ}
    (htotal : roots + high = 24) (hmass : high ≤ excess)
    (hexcess : excess = 12) : 12 ≤ roots := by omega

theorem noHalfIntegralProfile {r n3 n4 n5 n6 n7 n8 m j h : ℤ}
    (hn3 : 0 ≤ n3) (hn4 : 0 ≤ n4) (hn5 : 0 ≤ n5) (hn6 : 0 ≤ n6)
    (hn7 : 0 ≤ n7) (hn8 : 0 ≤ n8)
    (hmass : 2 * r + 3 * n3 + 4 * n4 + 5 * n5 + 6 * n6 + 7 * n7 + 8 * n8 = 260)
    (hexcess : 3 * n3 + 8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8 = 120)
    (hm : 1 ≤ m) (hcapacity : 2 * r ≤ m * (m - 1))
    (hjmax : j ≤ 8) (hjdim : m ≤ 4 * j) (hneed : 14 - j ≤ h)
    (hcount : h ≤ (if j ≤ 3 then n3 else 0) + (if j ≤ 4 then n4 else 0) +
      (if j ≤ 5 then n5 else 0) + (if j ≤ 6 then n6 else 0) +
      (if j ≤ 7 then n7 else 0) + (if j ≤ 8 then n8 else 0))
    (henergy : h * m + 8 * r ≤ 52 * m) : False := by
  have hr := rootCountLowerBound hn4 hn5 hn6 hn7 hn8 hmass hexcess
  have hm13 : 13 ≤ m := by
    by_contra! hlt
    have hnon : 0 ≤ (m - 1) * (12 - m) := mul_nonneg (by omega) (by omega)
    nlinarith only [hr, hcapacity, hlt, hnon]
  have hjmin : 4 ≤ j := by omega
  interval_cases j <;> norm_num at hcount hjdim hneed
  · have hstrong : 180 ≤ 2 * r := by omega
    have hmul : 10 * m ≤ h * m := mul_le_mul_of_nonneg_right hneed (by omega)
    omega
  all_goals omega


/-- A nonempty family with uniformly half-integral coordinates would need more
deficiency or more coordinate energy than a 137-line frame has available. -/
theorem halfIntegralBudgetContradiction {P : Type} [Fintype P]
    (d : P → ℤ) (H : Finset P) (m j : ℤ)
    (hDef : ∀ p, d p = 0 ∨ 2 ≤ d p)
    (hMass : ∑ p, d p = 260) (hExcess : ∑ p, d p * (d p - 2) = 120)
    (hm : 13 ≤ m) (hj : j ≤ 13) (hHalfNorm : m ≤ 4 * j)
    (hNeed : 14 - j ≤ (H.card : ℤ)) (hMin : ∀ p ∈ H, j ≤ d p)
    (hEnergy : (H.card : ℤ) * m + 8 * ((Finset.univ.filter (fun p => d p = 2)).card : ℤ)
        ≤ 52 * m) : False := by
  classical
  have hj4 : 4 ≤ j := by omega
  have hCostsNonnegative (p : P) : 0 ≤ d p * (d p - 2) := by
    rcases hDef p with h | h
    · simp [h]
    · exact mul_nonneg (by omega) (by omega)
  have hHalfCost (p : P) (hp : p ∈ H) : j * (j - 2) ≤ d p * (d p - 2) := by
    have hpj := hMin p hp
    have h := mul_nonneg (show 0 ≤ d p - j by omega) (show 0 ≤ d p + j - 2 by omega)
    nlinarith only [h]
  have hBudget : (H.card : ℤ) * (j * (j - 2)) ≤ 120 := by
    calc
      _ = ∑ _p ∈ H, j * (j - 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ H, d p * (d p - 2) := Finset.sum_le_sum hHalfCost
      _ ≤ ∑ p, d p * (d p - 2) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun p _ _ => hCostsNonnegative p)
      _ = _ := hExcess
  have hjFactor : 0 ≤ j * (j - 2) := mul_nonneg (by omega) (by omega)
  have hWeak := mul_le_mul_of_nonneg_right hNeed hjFactor
  have hjEq : j = 4 := by
    by_contra hne
    have : 5 ≤ j := by omega
    interval_cases j <;> norm_num at hWeak <;> omega
  subst j
  let f (p : P) := d p * (d p - 3) + (if d p = 2 then (2 : ℤ) else 0)
  have hf0 (p : P) : 0 ≤ f p := by
    rcases hDef p with h | h
    · simp [f, h]
    · by_cases hTwo : d p = 2
      · norm_num [f, hTwo]
      · simpa [f, hTwo] using mul_nonneg (show 0 ≤ d p by omega)
          (show 0 ≤ d p - 3 by omega)
  have hf4 (p : P) (hp : p ∈ H) : 4 ≤ f p := by
    have hp4 := hMin p hp
    have hTwo : d p ≠ 2 := by omega
    have h := mul_nonneg (show 0 ≤ d p - 4 by omega) (show 0 ≤ d p + 1 by omega)
    simp only [f, hTwo, if_false, add_zero]
    nlinarith only [h]
  have hfSum : ∑ p, f p = 2 * ((Finset.univ.filter (fun p => d p = 2)).card : ℤ) - 140 := by
    have hPoint (p : P) : f p = d p * (d p - 2) - d p + (if d p = 2 then 2 else 0) := by
      unfold f
      ring
    simp_rw [hPoint]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hMass, hExcess, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hfBudget : (H.card : ℤ) * 4 ≤ 2 * ((Finset.univ.filter (fun p => d p = 2)).card : ℤ) - 140 := by
    calc
      _ = ∑ _p ∈ H, (4 : ℤ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ H, f p := Finset.sum_le_sum hf4
      _ ≤ ∑ p, f p := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun p _ _ => hf0 p)
      _ = _ := hfSum
  have hCost := mul_le_mul_of_nonneg_right (show 10 ≤ (H.card : ℤ) by omega)
    (show 0 ≤ m by omega)
  omega

end Order12.Deficit20
