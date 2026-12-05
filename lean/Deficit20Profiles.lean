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

end Order12.Deficit20
