import Lean

namespace Order12.Deficit20.Reflection

def pairResidue (p : Nat) (t e u w : Fin p) : Prop :=
  t.val ≠ 0 →
    (t.val * t.val) % p = (e.val * e.val) % p →
    (u.val * u.val) % p = (w.val * w.val) % p →
    (t.val * u.val) % p = (e.val * w.val) % p →
    (if e.val = t.val then w.val else (p - w.val) % p) = u.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem pairResidue5 : ∀ t e u w : Fin 5, pairResidue 5 t e u w := by
  unfold pairResidue
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem pairResidue7 : ∀ t e u w : Fin 7, pairResidue 7 t e u w := by
  unfold pairResidue
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem pairResidue11 : ∀ t e u w : Fin 11, pairResidue 11 t e u w := by
  unfold pairResidue
  decide

theorem parityFromSquares :
    ∀ a b : Fin 4, (a.val * a.val) % 4 = (b.val * b.val) % 4 →
      a.val % 2 = b.val % 2 := by
  decide

theorem squareZero {p : Nat} (hp : p = 5 ∨ p = 7 ∨ p = 11) :
    ∀ e : Fin p, (e.val * e.val) % p = 0 → e.val = 0 := by
  rcases hp with rfl | rfl | rfl <;> decide

theorem globalSign {ι : Type} {p : Nat} (hp : p = 5 ∨ p = 7 ∨ p = 11)
    (t e : ι → Fin p)
    (hsq : ∀ i, ((t i).val * (t i).val) % p = ((e i).val * (e i).val) % p)
    (hprod : ∀ i j, ((t i).val * (t j).val) % p = ((e i).val * (e j).val) % p) :
    ∃ flip : Bool, ∀ i, (if flip then (p - (e i).val) % p else (e i).val) = (t i).val := by
  classical
  have pair : ∀ v w x y : Fin p, pairResidue p v w x y := by
    rcases hp with rfl | rfl | rfl
    · exact pairResidue5
    · exact pairResidue7
    · exact pairResidue11
  by_cases h : ∃ j, (t j).val ≠ 0
  · obtain ⟨j, hj⟩ := h
    refine ⟨if (e j).val = (t j).val then false else true, ?_⟩
    intro i
    have hi := pair (t j) (e j) (t i) (e i) hj (hsq j) (hsq i) (hprod j i)
    by_cases he : (e j).val = (t j).val <;> simpa [pairResidue, he] using hi
  · refine ⟨false, ?_⟩
    intro i
    have ht : (t i).val = 0 := by
      by_cases hti : (t i).val = 0
      · exact hti
      · exact False.elim (h ⟨i, hti⟩)
    have he := squareZero hp (e i) (by simpa [ht] using (hsq i).symm)
    simp [ht, he]

end Order12.Deficit20.Reflection
