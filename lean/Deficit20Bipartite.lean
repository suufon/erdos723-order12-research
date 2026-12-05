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
    interval_cases a <;> omega
  have hsmall := hSmall (hCapacity.trans hab81)
  have hpeak := hPeak (hCapacity.trans hab81)
  rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    interval_cases a <;> interval_cases b <;> interval_cases d <;>
      norm_num [smallEndpointBound] at hpeak <;> omega

end Order12.Deficit20


open Finset

namespace Order12.Deficit20

def bipartiteRowDegree {A B : Type} [Fintype B]
    (edge : A → B → Prop) [DecidableRel edge] (a : A) : ℕ :=
  (univ.filter (edge a)).card

def bipartiteColumnDegree {A B : Type} [Fintype A]
    (edge : A → B → Prop) [DecidableRel edge] (b : B) : ℕ :=
  (univ.filter (fun a => edge a b)).card

theorem sumBipartiteDegrees {A B : Type} [Fintype A] [Fintype B]
    (edge : A → B → Prop) [DecidableRel edge] :
    (∑ a, bipartiteRowDegree edge a) = ∑ b, bipartiteColumnDegree edge b := by
  have hr (a : A) : bipartiteRowDegree edge a = ∑ b, if edge a b then 1 else 0 := by
    rw [bipartiteRowDegree, sum_boole, Nat.cast_id]
  have hc (b : B) : bipartiteColumnDegree edge b = ∑ a, if edge a b then 1 else 0 := by
    rw [bipartiteColumnDegree, sum_boole, Nat.cast_id]
  simp_rw [hr, hc]
  exact sum_comm

/-- Bound the edge count by inspecting the neighbors of one vertex. On the
other side they have degree at most the endpoint budget minus that vertex's
degree. The remaining vertices use the trivial bound given by the part size. -/
theorem bipartitePeakEdgeBound {A B : Type} [Fintype A] [Fintype B]
    (edge : A → B → Prop) [DecidableRel edge] (x : A) (K : ℕ)
    (hEnd : ∀ a b, edge a b → bipartiteRowDegree edge a + bipartiteColumnDegree edge b ≤ K) :
    let a := Fintype.card A
    let b := Fintype.card B
    let d := bipartiteRowDegree edge x
    let e := ∑ v, bipartiteRowDegree edge v
    e + d * d + a * d ≤ K * d + a * b := by
  let d := bipartiteRowDegree edge x
  change (∑ v, bipartiteRowDegree edge v) + d * d + Fintype.card A * d ≤
    K * d + Fintype.card A * Fintype.card B
  have hp (y : B) : bipartiteColumnDegree edge y + (if edge x y then d + Fintype.card A else 0) ≤
      Fintype.card A + (if edge x y then K else 0) := by
    by_cases he : edge x y
    · have hh := hEnd x y he
      change d + bipartiteColumnDegree edge y ≤ K at hh
      simp only [he, if_true]
      omega
    · simpa only [he, if_false, add_zero, bipartiteColumnDegree, card_univ] using
        card_le_card (filter_subset (fun a => edge a y) univ)
  have hIf (k : ℕ) : (∑ y : B, if edge x y then k else 0) = d * k := by
    rw [← sum_filter]
    simp [d, bipartiteRowDegree, nsmul_eq_mul]
  have hh := sum_le_sum (s := (univ : Finset B)) (fun y _ => hp y)
  rw [sum_add_distrib, sum_add_distrib, hIf, hIf, ← sumBipartiteDegrees edge] at hh
  simp only [sum_const, card_univ, nsmul_eq_mul] at hh
  calc
    _ = (∑ v, bipartiteRowDegree edge v) + d * (d + Fintype.card A) := by ring
    _ ≤ Fintype.card B * Fintype.card A + d * K := hh
    _ = _ := by ring

theorem existsBipartitePeakRow {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (edge : A → B → Prop) [DecidableRel edge] :
    ∃ x : A, (∑ v, bipartiteRowDegree edge v) ≤ Fintype.card A * bipartiteRowDegree edge x := by
  obtain ⟨x, _, hMax⟩ := exists_max_image (univ : Finset A) (bipartiteRowDegree edge) univ_nonempty
  refine ⟨x, ?_⟩
  calc
    (∑ v, bipartiteRowDegree edge v) ≤ ∑ _v : A, bipartiteRowDegree edge x :=
      sum_le_sum (fun v hv => hMax v hv)
    _ = _ := by simp [sum_const, nsmul_eq_mul]

end Order12.Deficit20
