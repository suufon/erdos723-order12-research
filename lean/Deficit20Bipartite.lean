import Mathlib

namespace Order12.Deficit20

theorem smallBipartiteMomentCases {e n3 n4 n5 n6 n7 n8 : Nat} (he : e ≤ 81)
    (hdiff : 2 * e = 140 + 4 * n4 + 10 * n5 + 18 * n6 + 28 * n7 + 40 * n8)
    (hexcess : 3 * n3 + 8 * n4 + 15 * n5 + 24 * n6 + 35 * n7 + 48 * n8 = 120) :
    n7 = 0 ∧ n8 = 0 ∧
      ((e = 70 ∧ n4 = 0 ∧ n5 = 0 ∧ n6 = 0) ∨
       (e = 75 ∧ n4 = 0 ∧ n5 = 1 ∧ n6 = 0) ∨
       (e = 76 ∧ n4 = 3 ∧ n5 = 0 ∧ n6 = 0) ∨
       (e = 79 ∧ n4 = 0 ∧ n5 = 0 ∧ n6 = 1) ∨
       (e = 80 ∧ n4 = 0 ∧ n5 = 2 ∧ n6 = 0) ∨
       (e = 81 ∧ n4 = 3 ∧ n5 = 1 ∧ n6 = 0)) := by
  have h7 : n7 = 0 := by omega
  have h8 : n8 = 0 := by omega
  have hd : n4 % 3 = 0 := by omega
  have hb4 : n4 ≤ 5 := by omega
  have hb5 : n5 ≤ 2 := by omega
  have hb6 : n6 ≤ 1 := by omega
  interval_cases n4 <;> interval_cases n5 <;> interval_cases n6 <;> omega


/-- Endpoint-degree bounds supplied by the six low-edge deficiency profiles. -/
def smallEndpointBound (e : ℕ) : ℕ :=
  if e = 70 then 14 else if e = 75 then 16 else if e = 80 then 18 else if e = 81 then 19 else 17

/-- A bound from a single maximum-degree vertex rules out every small model
except the three dense cases. The peak inequality is written without subtraction. -/
theorem bipartiteSizeAfterPeakBound {a b e d : ℕ}
    (hab : a ≤ b) (hSize : a + b ≤ 20)
    (h70 : 70 ≤ e) (hCapacity : e ≤ a * b) (hFrame : e ≤ 13 * a)
    (hDb : d ≤ b) (hD13 : d ≤ 13) (hAverage : e ≤ a * d)
    (hSmall : e ≤ 81 → e = 70 ∨ e = 75 ∨ e = 76 ∨ e = 79 ∨ e = 80 ∨ e = 81)
    (hPeak : e ≤ 81 → e + d * d + a * d ≤ smallEndpointBound e * d + a * b) :
    7 ≤ a ∧ (19 ≤ a + b ∨
      (e = 80 ∧ ((a = 8 ∧ b = 10) ∨ (a = 9 ∧ b = 9))) ∨
      (e = 81 ∧ a = 9 ∧ b = 9)) := by
  have ha7 : 7 ≤ a := by
    by_contra! ha
    have ha6 : a = 6 := by omega
    subst a
    have hb14 : b ≤ 14 := by omega
    have hd12 : 12 ≤ d := by omega
    have he78 : e ≤ 78 := by omega
    have hs := hSmall (by omega)
    have hh := hPeak (by omega)
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (interval_cases d <;> norm_num [smallEndpointBound] at hh <;> omega)
  refine ⟨ha7, ?_⟩
  by_cases hlarge : 19 ≤ a + b
  · exact Or.inl hlarge
  right
  have ha9 : a ≤ 9 := by omega
  have hb11 : b ≤ 11 := by omega
  have hd11 : d ≤ 11 := le_trans hDb hb11
  have he9d : e ≤ 9 * d := hAverage.trans (Nat.mul_le_mul_right d ha9)
  have hd8 : 8 ≤ d := by omega
  have hab81 : a * b ≤ 81 := by
    have hm : a * b ≤ a * (18 - a) := Nat.mul_le_mul_left a (by omega)
    have heq : a * (18 - a) = 18 * a - a * a := by rw [Nat.mul_sub_left_distrib, Nat.mul_comm a 18]
    rw [heq] at hm
    have hs : a * a ≤ 18 * a := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left a (show a ≤ 18 by omega)
    have hf : 18 * a ≤ a * a + 81 := by nlinarith only [Nat.zero_le ((a : ℤ) - 9)^2]
    omega
  have hsmall := hSmall (hCapacity.trans hab81)
  have hpeak := hPeak (hCapacity.trans hab81)
  rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    interval_cases a <;> interval_cases b <;> interval_cases d <;>
      norm_num [smallEndpointBound] at hpeak <;> omega

end Order12.Deficit20
