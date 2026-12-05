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

end Order12.Deficit20
