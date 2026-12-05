import Lean

namespace Order12.Arithmetic

theorem contribution {a b : Nat} (h : (1 + a) % 3 = b % 3) :
    2 ≤ a + 2 * b := by omega

theorem tightContribution {a b : Nat} (h : (1 + a) % 3 = b % 3)
    (hs : a + 2 * b = 2) :
    (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega

theorem smallSignedSupport {a b : Nat}
    (ha : 27 ≤ a + 2 * b) (hb : 27 ≤ 2 * a + b)
    (hcap : a + b ≤ 20) (hmod : (a + b) % 3 = 0) :
    a = 9 ∧ b = 9 := by omega

theorem slotCapacity {pins spares protectedCount keep : Nat}
    (hkeep : 3 ≤ keep) (hprotect : protectedCount + spares ≤ 3)
    (hpins : protectedCount ≤ pins) :
    pins + spares - keep ≤ pins - protectedCount := by omega

end Order12.Arithmetic
