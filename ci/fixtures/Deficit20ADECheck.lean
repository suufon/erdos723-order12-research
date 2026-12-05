import Mathlib

/- Adapted from proofs/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R1.H2.lean at 1c0dc481caf15fcb6713e694ecd98154685bf387 (Apache-2.0).

   Changes: retain reusable declarations, specialize the frame to 137 blocks,

   and use rank and degree bounds directly in the unsigned edge model. -/

open Finset


open scoped BigOperators Matrix

namespace Order12.Deficit20

theorem affineTwoDistanceBound {R K : Type} [Fintype R] [Fintype K]
    (a b : R → K → ℝ) (v : K → ℝ)
    (hdiag : ∀ i, a i ⬝ᵥ b i = 2)
    (hoff : ∀ i j, i ≠ j → a i ⬝ᵥ b j = 0 ∨ a i ⬝ᵥ b j = 1)
    (hcommon : ∀ j, v ⬝ᵥ b j = 2) :
    Fintype.card R ≤ (Fintype.card K + 1).choose 2 := by
  classical
  let A (i : R) : Matrix K K ℝ :=
    Matrix.vecMulVec (a i) (a i) -
      (1 / 4 : ℝ) • (Matrix.vecMulVec (a i) v + Matrix.vecMulVec v (a i))
  have hSym (i : R) (x y : K) : A i x y = A i y x := by
    simp [A, Matrix.vecMulVec_apply]
    ring
  let phi (i : R) : Sym2 K → ℝ := Sym2.lift ⟨A i, hSym i⟩
  have hEval (i j : R) : b j ⬝ᵥ (A i *ᵥ b j) = if i = j then 2 else 0 := by
    have hp : b j ⬝ᵥ (A i *ᵥ b j) = (a i ⬝ᵥ b j) * ((a i ⬝ᵥ b j) - 1) := by
      simp only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [dotProduct_comm (b j) (a i), dotProduct_comm (b j) v, hcommon j]
      ring
    rw [hp]
    by_cases hij : i = j
    · subst j
      norm_num [hdiag i]
    · rcases hoff i j hij with hh | hh <;> norm_num [hij, hh]
  have hind : LinearIndependent ℝ phi := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hz : ∑ i, c i • A i = 0 := by
      ext x y
      have hAt := congrFun hc s(x, y)
      simpa [phi, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hAt
    let eval : Matrix K K ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => b j ⬝ᵥ (M *ᵥ b j)
        map_add' := by intro M N; simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := by
          intro k M
          simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hs : (∑ i, c i * (if i = j then 2 else 0)) = 0 := by
      have h := congrArg eval hz
      rw [map_sum, map_zero] at h
      simpa [map_smul, eval, hEval, smul_eq_mul] using h
    have hterm (i : R) : c i * (if i = j then (2 : ℝ) else 0) =
        if i = j then c j * 2 else 0 := by
      by_cases hi : i = j
      · subst i
        simp
      · simp [hi]
    simp_rw [hterm] at hs
    simpa using hs
  have hCard : Fintype.card R ≤ Fintype.card (Sym2 K) := by
    simpa [Module.finrank_pi] using hind.fintype_card_le_finrank
  have hSymCard : Fintype.card (Sym2 K) = (Fintype.card K + 1).choose 2 := by
    simpa using (Finset.card_sym2 (Finset.univ : Finset K))
  exact hCard.trans_eq hSymCard

theorem affineRootCoordinatesAtLeastTwelve {R K : Type} [Fintype R] [Fintype K]
    (a b : R → K → ℝ) (v : K → ℝ)
    (hdiag : ∀ i, a i ⬝ᵥ b i = 2)
    (hoff : ∀ i j, i ≠ j → a i ⬝ᵥ b j = 0 ∨ a i ⬝ᵥ b j = 1)
    (hcommon : ∀ j, v ⬝ᵥ b j = 2) (h70 : 70 ≤ Fintype.card R) :
    12 ≤ Fintype.card K := by
  by_contra! h
  have hm : Fintype.card K + 1 ≤ 12 := by omega
  have hb := affineTwoDistanceBound a b v hdiag hoff hcommon
  have hc := Nat.choose_le_choose 2 hm
  have h66 : Nat.choose 12 2 = 66 := by decide
  rw [h66] at hc
  omega

end Order12.Deficit20

namespace Order12.Deficit20

theorem affineRootSpanRankAtLeastTwelve {R P : Type} [Fintype R] [Fintype P]
    (u : R → P → ℝ) (v : P → ℝ)
    (hdiag : ∀ i, u i ⬝ᵥ u i = 2)
    (hoff : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0 ∨ u i ⬝ᵥ u j = 1)
    (hcommon : ∀ j, v ⬝ᵥ u j = 2) (h70 : 70 ≤ Fintype.card R) :
    12 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)) := by
  classical
  let W := Submodule.span ℝ (Set.range u)
  let basis := Module.finBasis ℝ W
  let lift (i : R) : W := ⟨u i, Submodule.subset_span (Set.mem_range_self i)⟩
  let b (i : R) (k : Fin (Module.finrank ℝ W)) : ℝ := basis.repr (lift i) k
  have hExpand (i : R) : (∑ k, b i k • (basis k : P → ℝ)) = u i := by
    have h := congrArg W.subtype (basis.sum_repr (lift i))
    simpa only [map_sum, map_smul, Submodule.subtype_apply, b, lift] using h
  have hEval (z : P → ℝ) (j : R) :
      (fun k => z ⬝ᵥ (basis k : P → ℝ)) ⬝ᵥ b j = z ⬝ᵥ u j := by
    rw [← hExpand j]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro k _
    ring
  let a (i : R) (k : Fin (Module.finrank ℝ W)) : ℝ := u i ⬝ᵥ (basis k : P → ℝ)
  let w (k : Fin (Module.finrank ℝ W)) : ℝ := v ⬝ᵥ (basis k : P → ℝ)
  have ht := affineRootCoordinatesAtLeastTwelve a b w
    (fun i => (hEval (u i) i).trans (hdiag i))
    (fun i j h => by simpa only [a, hEval (u i) j] using hoff i j h)
    (fun j => (hEval v j).trans (hcommon j)) h70
  simpa [W] using ht

end Order12.Deficit20


namespace Order12.Deficit19

theorem extend_at_degree_twelve
    {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P]
    (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (p : P) (hdegree : (univ.filter (fun l => p ∈ B l)).card = 12) :
    ∃ N : Finset P, N.card = 13 ∧ p ∈ N ∧ ∀ l, (N ∩ B l).card = 1 := by
  classical
  let D := univ.filter fun l => p ∈ B l
  let U := D.biUnion fun l => (B l).erase p
  have hpencil {l : L} (hl : l ∈ D) : p ∈ B l := (mem_filter.mp hl).2
  have hdisj : (D : Set L).PairwiseDisjoint fun l => (B l).erase p := by
    intro l hl m hm e
    apply Finset.disjoint_left.mpr
    intro z hzl hzm
    have h := Finset.card_eq_one_iff_existsUnique.mp (hmeet l m e)
    exact (mem_erase.mp hzl).1 (h.unique
      (mem_inter.mpr ⟨(mem_erase.mp hzl).2, (mem_erase.mp hzm).2⟩)
      (mem_inter.mpr ⟨hpencil hl, hpencil hm⟩))
  have hpU : p ∉ U := by simp [U]
  refine ⟨univ \ U, ?_, by simpa using hpU, ?_⟩
  · have hu : U.card = 144 := by
      rw [card_biUnion hdisj]
      have h : ∀ l ∈ D, ((B l).erase p).card = 12 := fun l hl => by
        rw [card_erase_of_mem (hpencil hl), hsize]
      calc _ = ∑ _l ∈ D, 12 := sum_congr rfl h
        _ = 144 := by simp [D, hdegree]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hp, hu]
  · intro l
    have heq : (univ \ U) ∩ B l = B l \ U := by ext z; simp [and_comm]
    rw [heq]
    by_cases hl : p ∈ B l
    · suffices he : B l \ U = {p} by simp [he]
      ext z
      by_cases e : z = p
      · subst z; simp [hl, hpU]
      · have hu (hz : z ∈ B l) : z ∈ U := mem_biUnion.mpr
          ⟨l, mem_filter.mpr ⟨mem_univ _, hl⟩, mem_erase.mpr ⟨e, hz⟩⟩
        simpa [e, mem_sdiff] using hu
    · have hrestrict : (D : Set L).PairwiseDisjoint fun m => B l ∩ (B m).erase p :=
        fun x hx y hy hxy => (hdisj hx hy hxy).mono inter_subset_right inter_subset_right
      have hsum : (B l ∩ U).card = 12 := by
        rw [inter_biUnion, card_biUnion hrestrict]
        have heach (m) (hm : m ∈ D) : (B l ∩ (B m).erase p).card = 1 := by
          have e : B l ∩ (B m).erase p = B l ∩ B m := by
            ext z; by_cases h : z = p
            · subst z; simp [hl]
            · simp [h]
          rw [e]; exact hmeet l m (fun e => hl (e ▸ hpencil hm))
        calc _ = ∑ _m ∈ D, 1 := sum_congr rfl heach
          _ = 12 := by simp [D, hdegree]
      have h := card_sdiff_add_card_inter (B l) U
      rw [hsum, hsize] at h
      omega

section Incidence

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

def deg (B : L → Finset P) (p : P) : ℕ :=
  (univ.filter fun l => p ∈ B l).card

def defic (B : L → Finset P) (p : P) : ℤ :=
  13 - (deg B p : ℤ)

def IsHole (B : L → Finset P) (p q : P) : Prop :=
  p ≠ q ∧ ∀ l, ¬ (p ∈ B l ∧ q ∈ B l)

def coveredNbrs (B : L → Finset P) (p : P) : Finset P :=
  (univ.filter fun l => p ∈ B l).biUnion fun l => (B l).erase p

def holeNbrs (B : L → Finset P) (p : P) : Finset P :=
  (univ.erase p) \ coveredNbrs B p

lemma mem_coveredNbrs {B : L → Finset P} {p q : P} :
    q ∈ coveredNbrs B p ↔ q ≠ p ∧ ∃ l, p ∈ B l ∧ q ∈ B l := by
  simp only [coveredNbrs, mem_biUnion, mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨l, hp, hne, hq⟩; exact ⟨hne, l, hp, hq⟩
  · rintro ⟨hne, l, hp, hq⟩; exact ⟨l, hp, hne, hq⟩

lemma mem_holeNbrs {B : L → Finset P} {p q : P} :
    q ∈ holeNbrs B p ↔ IsHole B p q := by
  simp only [holeNbrs, mem_sdiff, mem_erase, mem_univ, and_true, mem_coveredNbrs, IsHole]
  constructor
  · rintro ⟨hqp, hnc⟩
    exact ⟨hqp.symm, fun l ⟨hp, hq⟩ => hnc ⟨hqp, l, hp, hq⟩⟩
  · rintro ⟨hpq, hnl⟩
    exact ⟨hpq.symm, fun ⟨_, l, hp, hq⟩ => hnl l ⟨hp, hq⟩⟩

lemma pencil_pairwiseDisjoint (B : L → Finset P)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    ((univ.filter fun l => p ∈ B l) : Set L).PairwiseDisjoint fun l => (B l).erase p := by
  intro l hl m hm e
  apply Finset.disjoint_left.mpr
  intro z hzl hzm
  have h := Finset.card_eq_one_iff_existsUnique.mp (hmeet l m e)
  exact (mem_erase.mp hzl).1 (h.unique
    (mem_inter.mpr ⟨(mem_erase.mp hzl).2, (mem_erase.mp hzm).2⟩)
    (mem_inter.mpr ⟨(mem_filter.mp hl).2, (mem_filter.mp hm).2⟩))

lemma card_coveredNbrs (B : L → Finset P)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    (coveredNbrs B p).card = 12 * deg B p := by
  rw [coveredNbrs, card_biUnion (pencil_pairwiseDisjoint B hmeet p)]
  have heach : ∀ l ∈ univ.filter (fun l => p ∈ B l), ((B l).erase p).card = 12 := fun l hl => by
    rw [card_erase_of_mem (mem_filter.mp hl).2, hsize]
  rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_comm]; rfl

lemma deg_le_13 (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    deg B p ≤ 13 := by
  have hsub : coveredNbrs B p ⊆ univ.erase p := fun q hq =>
    mem_erase.mpr ⟨(mem_coveredNbrs.mp hq).1, mem_univ _⟩
  have hle := card_le_card hsub
  rw [card_coveredNbrs B hsize hmeet p, card_erase_of_mem (mem_univ p), card_univ, hp] at hle
  omega

lemma card_holeNbrs (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    (holeNbrs B p).card = 12 * (13 - deg B p) := by
  have hsub : coveredNbrs B p ⊆ univ.erase p := fun q hq =>
    mem_erase.mpr ⟨(mem_coveredNbrs.mp hq).1, mem_univ _⟩
  have hle := deg_le_13 B hp hsize hmeet p
  rw [holeNbrs, card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ p), card_univ, hp,
    card_coveredNbrs B hsize hmeet p]
  omega
end Incidence

/-- Elementary graph walk. -/
inductive Walk {α : Type*} (E : α → α → Prop) : ℕ → α → α → Prop
  | nil (a : α) : Walk E 0 a a
  | cons {n : ℕ} {a b c : α} : E a b → Walk E n b c → Walk E (n + 1) a c

lemma Walk.append {α : Type*} {E : α → α → Prop} {m n : ℕ} {a b c : α}
    (w1 : Walk E m a b) (w2 : Walk E n b c) : Walk E (m + n) a c := by
  induction w1 with
  | nil _ => simpa using w2
  | @cons k x y z hxy _ ih =>
    have := Walk.cons hxy (ih w2)
    simpa [Nat.succ_add] using this

lemma Walk.reverse {α : Type*} {E : α → α → Prop} (hsym : Symmetric E)
    {n : ℕ} {a b : α} (w : Walk E n a b) : Walk E n b a := by
  induction w with
  | nil x => exact Walk.nil x
  | @cons k x y z hxy _ ih =>
    exact ih.append (Walk.cons (hsym hxy) (Walk.nil x))

lemma Walk.toFun {α : Type*} {E : α → α → Prop} {n : ℕ} {a b : α} (w : Walk E n a b) :
    ∃ f : Fin (n + 1) → α, f 0 = a ∧ f ⟨n, Nat.lt_succ_self n⟩ = b ∧
      ∀ (i : Fin n), E (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  induction w with
  | nil x => exact ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
  | @cons k x y z hxy w' ih =>
    obtain ⟨f, hf0, hfk, hfstep⟩ := ih
    refine ⟨fun i => if h : i.val = 0 then x else f ⟨i.val - 1, by omega⟩, by simp, ?_, ?_⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      exact hfk
    · intro i
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.sub_self]
        have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0, hf0]; exact hxy
      · simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        have hi' : i.val - 1 < k := by omega
        have hstep := hfstep ⟨i.val - 1, hi'⟩
        have heq : (⟨i.val - 1 + 1, Nat.succ_lt_succ hi'⟩ : Fin (k + 1)) = ⟨i.val, by omega⟩ := by
          ext; dsimp; omega
        rw [heq] at hstep; exact hstep

section Frame137

def dot {α : Type*} [Fintype α] (x y : α → ℝ) : ℝ := ∑ a : α, x a * y a

lemma dot_comm {α : Type*} [Fintype α] (x y : α → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_add_left {α : Type*} [Fintype α] (x y z : α → ℝ) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

lemma dot_add_right {α : Type*} [Fintype α] (x y z : α → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

lemma dot_sub_left {α : Type*} [Fintype α] (x y z : α → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma dot_sub_right {α : Type*} [Fintype α] (x y z : α → ℝ) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma dot_smul_left {α : Type*} [Fintype α] (c : ℝ) (x y : α → ℝ) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

lemma dot_smul_right {α : Type*} [Fintype α] (c : ℝ) (x y : α → ℝ) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_neg_left {α : Type*} [Fintype α] (x y : α → ℝ) : dot (-x) y = -dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]

lemma dot_neg_right {α : Type*} [Fintype α] (x y : α → ℝ) : dot x (-y) = -dot x y := by
  rw [dot_comm, dot_neg_left, dot_comm]

lemma dot_zero_left {α : Type*} [Fintype α] (y : α → ℝ) : dot 0 y = 0 := by simp [dot]
lemma dot_zero_right {α : Type*} [Fintype α] (x : α → ℝ) : dot x 0 = 0 := by simp [dot]

lemma dot_sum_left {α ι : Type*} [Fintype α] (s : Finset ι) (g : ι → α → ℝ) (y : α → ℝ) :
    dot (∑ i ∈ s, g i) y = ∑ i ∈ s, dot (g i) y := by
  simp only [dot, Finset.sum_apply, sum_mul]; rw [Finset.sum_comm]

lemma dot_sum_right {α ι : Type*} [Fintype α] (s : Finset ι) (x : α → ℝ) (g : ι → α → ℝ) :
    dot x (∑ i ∈ s, g i) = ∑ i ∈ s, dot x (g i) := by
  rw [dot_comm, dot_sum_left]; exact sum_congr rfl fun i _ => dot_comm _ _

lemma dot_self_nonneg {α : Type*} [Fintype α] (x : α → ℝ) : 0 ≤ dot x x :=
  sum_nonneg fun a _ => mul_self_nonneg (x a)

lemma dot_self_eq_zero {α : Type*} [Fintype α] {x : α → ℝ} : dot x x = 0 ↔ x = 0 := by
  constructor
  · intro h; ext a
    have h0 : x a * x a = 0 :=
      (sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (x b)).mp h a (mem_univ a)
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp [dot]

lemma dot_sq_le {α : Type*} [Fintype α] (x y : α → ℝ) : dot x y ^ 2 ≤ dot x x * dot y y := by
  by_cases hy : dot y y = 0
  · have hy0 : y = 0 := dot_self_eq_zero.mp hy
    rw [hy0, dot_zero_right, dot_zero_left]; norm_num
  · have hypos : 0 < dot y y := lt_of_le_of_ne (dot_self_nonneg y) (Ne.symm hy)
    have hnn := dot_self_nonneg (dot y y • x - dot x y • y)
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_smul_left, dot_smul_right,
      dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
      dot_comm y x] at hnn
    nlinarith

lemma dot_basis_left {α : Type*} [Fintype α] [DecidableEq α] (i : α) (y : α → ℝ) :
    dot (fun a => if a = i then (1 : ℝ) else 0) y = y i := by
  simp [dot]

lemma sum_smul_eq_zero_iff_of_gram {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q)) (c : R → ℝ) :
    (∑ p, c p • u p = 0) ↔ (∑ p, c p • w p = 0) := by
  rw [← dot_self_eq_zero, ← dot_self_eq_zero]
  have heq : dot (∑ p, c p • u p) (∑ p, c p • u p) = dot (∑ p, c p • w p) (∑ p, c p • w p) := by
    simp_rw [dot_sum_left, dot_sum_right, dot_smul_left, dot_smul_right, hgram]
  rw [heq]

noncomputable def gramEquiv {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q)) :
    Submodule.span ℝ (Set.range w) ≃ₗ[ℝ] Submodule.span ℝ (Set.range u) := by
  classical
  let toFun : Submodule.span ℝ (Set.range w) → Submodule.span ℝ (Set.range u) := fun x =>
    let c := ((Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2).choose
    ⟨∑ p, c p • u p, Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)⟩
  let invFun : Submodule.span ℝ (Set.range u) → Submodule.span ℝ (Set.range w) := fun y =>
    let c := ((Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2).choose
    ⟨∑ p, c p • w p, Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)⟩
  have hto_eq : ∀ (x : Submodule.span ℝ (Set.range w)) (c : R → ℝ),
      ∑ p, c p • w p = x.1 → (toFun x).1 = ∑ p, c p • u p := by
    intro x c hc
    dsimp [toFun]
    have hspec := ((Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2).choose_spec
    have hdiff : ∑ p, (((Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2).choose p - c p) • w p = 0 := by
      simp_rw [sub_smul, sum_sub_distrib, hspec, hc, sub_self]
    have hdiff_u := (sum_smul_eq_zero_iff_of_gram u w hgram _).mpr hdiff
    simp_rw [sub_smul, sum_sub_distrib] at hdiff_u
    exact sub_eq_zero.mp hdiff_u
  have hinv_eq : ∀ (y : Submodule.span ℝ (Set.range u)) (c : R → ℝ),
      ∑ p, c p • u p = y.1 → (invFun y).1 = ∑ p, c p • w p := by
    intro y c hc
    dsimp [invFun]
    have hspec := ((Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2).choose_spec
    have hdiff : ∑ p, (((Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2).choose p - c p) • u p = 0 := by
      simp_rw [sub_smul, sum_sub_distrib, hspec, hc, sub_self]
    have hdiff_w := (sum_smul_eq_zero_iff_of_gram u w hgram _).mp hdiff
    simp_rw [sub_smul, sum_sub_distrib] at hdiff_w
    exact sub_eq_zero.mp hdiff_w
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := fun x y => by
        obtain ⟨cx, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
        obtain ⟨cy, hcy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2
        apply Subtype.ext
        rw [hto_eq (x + y) (cx + cy) (by simp [add_smul, sum_add_distrib, hcx, hcy]),
          Submodule.coe_add, hto_eq x cx hcx, hto_eq y cy hcy]
        simp [add_smul, sum_add_distrib]
      map_smul' := fun r x => by
        obtain ⟨cx, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
        apply Subtype.ext
        rw [hto_eq (r • x) (r • cx) (by simp [mul_smul, ← smul_sum, hcx]),
          RingHom.id_apply, Submodule.coe_smul_of_tower, hto_eq x cx hcx]
        simp [mul_smul, ← smul_sum]
      left_inv := fun x => by
        obtain ⟨cx, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
        apply Subtype.ext
        rw [hinv_eq (toFun x) cx (hto_eq x cx hcx).symm, hcx]
      right_inv := fun y => by
        obtain ⟨cy, hcy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2
        apply Subtype.ext
        rw [hto_eq (invFun y) cy (hinv_eq y cy hcy).symm, hcy] }

lemma gramEquiv_apply_of_eq {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q))
    (x : Submodule.span ℝ (Set.range w)) (c : R → ℝ)
    (hc : ∑ p, c p • w p = x.1) :
    (gramEquiv u w hgram x).1 = ∑ p, c p • u p := by
  classical
  dsimp [gramEquiv]
  have hmem_u : ∃ c' : R → ℝ, ∑ p, c' p • w p = x.1 :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
  have hdiff : ∑ p, (hmem_u.choose p - c p) • w p = 0 := by
    simp_rw [sub_smul, sum_sub_distrib, hmem_u.choose_spec, hc, sub_self]
  have hdiff_u := (sum_smul_eq_zero_iff_of_gram u w hgram _).mpr hdiff
  simp_rw [sub_smul, sum_sub_distrib] at hdiff_u
  exact sub_eq_zero.mp hdiff_u

lemma gramEquiv_apply_gen {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q)) (p : R) :
    (gramEquiv u w hgram ⟨w p, Submodule.subset_span ⟨p, rfl⟩⟩).1 = u p := by
  classical
  rw [gramEquiv_apply_of_eq u w hgram _ (fun q => if q = p then 1 else 0) (by simp)]
  simp

lemma gramEquiv_dot {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    (u : R → P → ℝ) (w : R → V → ℝ)
    (hgram : ∀ p q, dot (u p) (u q) = dot (w p) (w q))
    (x y : Submodule.span ℝ (Set.range w)) :
    dot (gramEquiv u w hgram x).1 (gramEquiv u w hgram y).1 = dot x.1 y.1 := by
  obtain ⟨cx, hcx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp x.2
  obtain ⟨cy, hcy⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp y.2
  rw [gramEquiv_apply_of_eq u w hgram x cx hcx, gramEquiv_apply_of_eq u w hgram y cy hcy,
    ← hcx, ← hcy]
  simp_rw [dot_sum_left, dot_sum_right, dot_smul_left, dot_smul_right, hgram]

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

noncomputable def T (x : P → ℝ) (p : P) : ℝ :=
  Real.sqrt 12 * x p + ((13 - Real.sqrt 12) / 157) * ∑ q : P, x q

noncomputable def Tinv (x : P → ℝ) (p : P) : ℝ :=
  (1 / Real.sqrt 12) * x p + ((1 / 13 - 1 / Real.sqrt 12) / 157) * ∑ q : P, x q

private lemma sq_sqrt12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
private lemma sqrt12_ne_zero : Real.sqrt 12 ≠ 0 := by positivity

lemma T_symm (x y : P → ℝ) : dot (T x) y = dot x (T y) := by
  simp only [dot, T, add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum]
  have h1 : ∑ a : P, Real.sqrt 12 * x a * y a = ∑ a : P, x a * (Real.sqrt 12 * y a) :=
    sum_congr rfl fun a _ => by ring
  rw [h1]; ring

lemma Tinv_symm (x y : P → ℝ) : dot (Tinv x) y = dot x (Tinv y) := by
  simp only [dot, Tinv, add_mul, mul_add, sum_add_distrib, ← sum_mul, ← mul_sum]
  have h1 : ∑ a : P, 1 / Real.sqrt 12 * x a * y a = ∑ a : P, x a * (1 / Real.sqrt 12 * y a) :=
    sum_congr rfl fun a _ => by ring
  rw [h1]; ring

lemma T_sum (hp : Fintype.card P = 157) (x : P → ℝ) : ∑ p : P, T x p = 13 * ∑ p : P, x p := by
  simp only [T, sum_add_distrib, ← mul_sum, sum_const, card_univ, hp, nsmul_eq_mul]; ring

lemma Tinv_sum (hp : Fintype.card P = 157) (x : P → ℝ) : ∑ p : P, Tinv x p = (1 / 13) * ∑ p : P, x p := by
  simp only [Tinv, sum_add_distrib, ← mul_sum, sum_const, card_univ, hp, nsmul_eq_mul]; ring

lemma T_Tinv (hp : Fintype.card P = 157) (x : P → ℝ) : T (Tinv x) = x := by
  ext p; simp only [T, Tinv_sum hp]; dsimp [Tinv]
  have hs := sqrt12_ne_zero; field_simp [hs]
  have hsq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num); nlinarith

lemma Tinv_T (hp : Fintype.card P = 157) (x : P → ℝ) : Tinv (T x) = x := by
  ext p; simp only [Tinv, T_sum hp]; dsimp [T]
  have hs := sqrt12_ne_zero; field_simp [hs]
  have hsq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num); nlinarith

lemma T_T (hp : Fintype.card P = 157) (x : P → ℝ) (p : P) : T (T x) p = 12 * x p + ∑ q : P, x q := by
  rw [T, T_sum hp]; dsimp [T]
  have hsq : Real.sqrt 12 * Real.sqrt 12 = 12 := sq_sqrt12
  linear_combination (x p - (∑ q : P, x q) / 157) * hsq

lemma Tinv_Tinv (hp : Fintype.card P = 157) (x : P → ℝ) (p : P) :
    Tinv (Tinv x) p = (1 / 12) * x p - (1 / (12 * 169)) * ∑ q : P, x q := by
  rw [Tinv, Tinv_sum hp]; dsimp [Tinv]
  have hs := sqrt12_ne_zero; have hsq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  field_simp [hs]; ring_nf; rw [hsq]; ring

lemma T_ones (hp : Fintype.card P = 157) : T (fun _ : P => (1 : ℝ)) = fun _ => 13 := by
  ext p; simp [T, hp]

lemma Tinv_ones (hp : Fintype.card P = 157) : Tinv (fun _ : P => (1 : ℝ)) = fun _ => 1 / 13 := by
  ext p; simp [Tinv, hp]

lemma dot_T_T (hp : Fintype.card P = 157) (x y : P → ℝ) :
    dot (T x) (T y) = 12 * dot x y + (∑ p : P, x p) * (∑ q : P, y q) := by
  rw [T_symm]; simp only [dot, T_T hp, mul_add, sum_add_distrib, ← mul_sum, ← sum_mul]
  have h1 : ∑ a : P, x a * (12 * y a) = 12 * ∑ a : P, x a * y a := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [h1]

lemma dot_Tinv_Tinv (hp : Fintype.card P = 157) (x y : P → ℝ) :
    dot (Tinv x) (Tinv y) =
      (1 / 12) * dot x y - (1 / (12 * 169)) * (∑ p : P, x p) * (∑ q : P, y q) := by
  rw [Tinv_symm]; simp only [dot, Tinv_Tinv hp, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul]
  have h1 : ∑ a : P, x a * (1 / 12 * y a) = 1 / 12 * ∑ a : P, x a * y a := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [h1]; ring

def indR (S : Finset P) (p : P) : ℝ := if p ∈ S then 1 else 0
def basisE (p : P) (q : P) : ℝ := if q = p then 1 else 0
noncomputable def colF (B : L → Finset P) (l : L) : P → ℝ := Tinv (indR (B l))
noncomputable def proj (B : L → Finset P) (x : P → ℝ) : P → ℝ :=
  x - ∑ l : L, dot x (colF B l) • colF B l

noncomputable def projLin (B : L → Finset P) : (P → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun := proj B
  map_add' x y := by simp only [proj, dot_add_left, add_smul, sum_add_distrib]; abel
  map_smul' c x := by simp only [proj, dot_smul_left, mul_smul, ← smul_sum, smul_sub, RingHom.id_apply]

noncomputable def uVec (B : L → Finset P) (p : P) : P → ℝ := proj B (T (basisE p))
noncomputable def vVec (B : L → Finset P) : P → ℝ := proj B (fun _ => 1)

lemma colF_orthonormal (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (l m : L) :
    dot (colF B l) (colF B m) = if l = m then 1 else 0 := by
  dsimp [colF]; rw [dot_Tinv_Tinv hp]
  have hsum (k : L) : ∑ p : P, indR (B k) p = 13 := by
    simp [indR, sum_boole, filter_mem_eq_inter, hsize k]
  have hdot : dot (indR (B l)) (indR (B m)) = ((B l ∩ B m).card : ℝ) := by
    have : dot (indR (B l)) (indR (B m)) = ∑ p : P, if p ∈ B l ∩ B m then (1 : ℝ) else 0 := by
      dsimp [dot, indR]; apply sum_congr rfl; intro p _
      by_cases h1 : p ∈ B l <;> by_cases h2 : p ∈ B m <;> simp [h1, h2]
    rw [this, sum_boole, filter_mem_eq_inter, univ_inter]
  rw [hsum l, hsum m, hdot]
  by_cases e : l = m
  · subst e; simp [hsize l]; norm_num
  · simp [e, hmeet l m e]; norm_num

lemma proj_colF (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (m : L) :
    proj B (colF B m) = 0 := by
  dsimp [proj]
  have h : ∑ l : L, dot (colF B m) (colF B l) • colF B l = colF B m := by
    have heq : ∀ l : L, dot (colF B m) (colF B l) • colF B l = if l = m then colF B m else 0 := by
      intro l; rw [colF_orthonormal B hp hsize hmeet m l]
      by_cases e : l = m
      · subst e; simp
      · have e' : m ≠ l := Ne.symm e; simp [e, e']
    simp_rw [heq]; simp
  rw [h, sub_self]

lemma proj_symm (B : L → Finset P) (x y : P → ℝ) : dot (proj B x) y = dot x (proj B y) := by
  simp only [proj, dot_sub_left, dot_sub_right, dot_sum_left, dot_sum_right,
    dot_smul_left, dot_smul_right]
  congr 1; apply sum_congr rfl; intro l _; rw [dot_comm (colF B l) y]; ring

lemma proj_idem (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (x : P → ℝ) :
    proj B (proj B x) = proj B x := by
  have hlin : proj B (proj B x) = proj B x - ∑ l : L, dot x (colF B l) • proj B (colF B l) := by
    change projLin B (x - ∑ l : L, dot x (colF B l) • colF B l) = _
    rw [map_sub, map_sum]; congr 1; exact sum_congr rfl fun l _ => by rw [map_smul]; rfl
  rw [hlin]; simp [proj_colF B hp hsize hmeet]

lemma dot_proj_proj (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (x y : P → ℝ) :
    dot (proj B x) (proj B y) = dot x y - ∑ l : L, dot x (colF B l) * dot y (colF B l) := by
  rw [proj_symm, proj_idem B hp hsize hmeet]
  simp only [proj, dot_sub_right, dot_sum_right, dot_smul_right]
  congr 1; exact sum_congr rfl fun l _ => by ring

lemma dot_T_basisE_colF (B : L → Finset P) (hp : Fintype.card P = 157) (p : P) (l : L) :
    dot (T (basisE p)) (colF B l) = if p ∈ B l then 1 else 0 := by
  dsimp [colF]; rw [T_symm, T_Tinv hp]; unfold basisE indR; rw [dot_basis_left]

lemma dot_ones_colF (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (l : L) :
    dot (fun _ : P => (1 : ℝ)) (colF B l) = 1 := by
  dsimp [colF]; rw [← Tinv_symm, Tinv_ones hp]
  have hsum : ∑ p : P, indR (B l) p = 13 := by simp [indR, hsize l]
  simp only [dot, one_div]; rw [← mul_sum, hsum]; norm_num

theorem dot_uVec (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p q : P) :
    dot (uVec B p) (uVec B q) =
      (if p = q then 13 else 1) - ((univ.filter fun l => p ∈ B l ∧ q ∈ B l).card : ℝ) := by
  dsimp [uVec]; rw [dot_proj_proj B hp hsize hmeet, dot_T_T hp]
  have hbe : dot (basisE p) (basisE q) = if p = q then 1 else 0 := by unfold basisE; rw [dot_basis_left]
  have hs (r : P) : ∑ a : P, basisE r a = 1 := by simp [basisE]
  have hcol : ∑ l : L, dot (T (basisE p)) (colF B l) * dot (T (basisE q)) (colF B l) =
      ((univ.filter fun l => p ∈ B l ∧ q ∈ B l).card : ℝ) := by
    simp_rw [dot_T_basisE_colF B hp]
    have h1 : (∑ l : L, (if p ∈ B l then (1 : ℝ) else 0) * (if q ∈ B l then 1 else 0)) =
        ∑ l : L, if p ∈ B l ∧ q ∈ B l then (1 : ℝ) else 0 :=
      sum_congr rfl fun l _ => by by_cases h1 : p ∈ B l <;> by_cases h2 : q ∈ B l <;> simp [h1, h2]
    rw [h1, sum_boole]
  rw [hbe, hs p, hs q, hcol]
  by_cases e : p = q <;> simp [e] <;> ring

theorem dot_uVec_self (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    dot (uVec B p) (uVec B p) = (defic B p : ℝ) := by
  rw [dot_uVec B hp hsize hmeet p p]; simp [defic, deg]

theorem dot_uVec_ne (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    {p q : P} (hne : p ≠ q) :
    dot (uVec B p) (uVec B q) = if (∃ l, p ∈ B l ∧ q ∈ B l) then 0 else 1 := by
  rw [dot_uVec B hp hsize hmeet p q, if_neg hne]
  by_cases h : ∃ l, p ∈ B l ∧ q ∈ B l
  · rw [if_pos h]; obtain ⟨l0, hp0, hq0⟩ := h
    have hcard : (univ.filter fun l => p ∈ B l ∧ q ∈ B l).card = 1 := by
      refine card_eq_one.mpr ⟨l0, ?_⟩
      ext l; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hpl, hql⟩; by_contra hne_l
        have h1 := card_eq_one_iff_existsUnique.mp (hmeet l l0 hne_l)
        exact hne (h1.unique (mem_inter.mpr ⟨hpl, hp0⟩) (mem_inter.mpr ⟨hql, hq0⟩))
      · rintro rfl; exact ⟨hp0, hq0⟩
    rw [hcard]; norm_num
  · rw [if_neg h]
    have hcard : (univ.filter fun l => p ∈ B l ∧ q ∈ B l).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro l _ hc; exact h ⟨l, hc⟩
    rw [hcard]; norm_num

theorem dot_vVec_self_137 (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) :
    dot (vVec B) (vVec B) = 20 := by
  dsimp [vVec]; rw [dot_proj_proj B hp hsize hmeet]
  simp_rw [dot_ones_colF B hp hsize]; simp [dot, hp, hl]; norm_num

theorem dot_uVec_vVec (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p : P) :
    dot (uVec B p) (vVec B) = (defic B p : ℝ) := by
  dsimp [uVec, vVec]; rw [dot_proj_proj B hp hsize hmeet]
  have h1 : dot (T (basisE p)) (fun _ => 1) = 13 := by rw [T_symm, T_ones hp]; simp [dot, basisE]
  simp_rw [dot_T_basisE_colF B hp, dot_ones_colF B hp hsize, mul_one, sum_boole]
  rw [h1]; simp [defic, deg]

theorem sum_uVec_block (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (l : L) :
    ∑ p ∈ B l, uVec B p = vVec B := by
  have hsum_basis : ∑ p ∈ B l, basisE p = indR (B l) := by
    ext q; simp only [Finset.sum_apply, basisE, indR]
    by_cases hq : q ∈ B l
    · rw [if_pos hq, sum_eq_single q]
      · simp
      · intro p _ hpq; simp [Ne.symm hpq]
      · intro h; exact absurd hq h
    · rw [if_neg hq]; apply sum_eq_zero; intro p hpB
      have : q ≠ p := fun e => hq (e ▸ hpB); simp [this]
  have hT_lin : ∑ p ∈ B l, T (basisE p) = T (indR (B l)) := by
    rw [← hsum_basis]; ext q; simp only [Finset.sum_apply, T, sum_add_distrib, ← mul_sum]
    congr 1; rw [Finset.sum_comm]
  have hT_ind : T (indR (B l)) = (12 : ℝ) • colF B l + fun _ => 1 := by
    have hC : T (T (indR (B l))) = (12 : ℝ) • indR (B l) + (13 : ℝ) • fun _ => 1 := by
      ext q; rw [T_T hp]
      have hsum : ∑ p : P, indR (B l) p = 13 := by simp [indR, sum_boole, filter_mem_eq_inter, hsize l]
      simp [hsum]
    have hinv := congrArg Tinv hC; rw [Tinv_T hp] at hinv; rw [hinv]
    ext q; dsimp [colF]
    have hlin : Tinv ((12 : ℝ) • indR (B l) + (13 : ℝ) • fun _ => 1) q =
        12 * Tinv (indR (B l)) q + 13 * Tinv (fun _ => 1) q := by
      simp only [Tinv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]; ring
    rw [hlin, Tinv_ones hp]; simp
  have hproj_sum : ∑ p ∈ B l, uVec B p = proj B (∑ p ∈ B l, T (basisE p)) := by
    change ∑ p ∈ B l, projLin B (T (basisE p)) = projLin B (∑ p ∈ B l, T (basisE p)); rw [map_sum]
  rw [hproj_sum, hT_lin, hT_ind]
  change projLin B ((12 : ℝ) • colF B l + fun _ => 1) = vVec B
  rw [map_add, map_smul]
  change (12 : ℝ) • proj B (colF B l) + vVec B = vVec B
  rw [proj_colF B hp hsize hmeet l, smul_zero, zero_add]

theorem frame_identity (B : L → Finset P) (hp : Fintype.card P = 157)
    (x : P → ℝ) (hx : proj B x = x) :
    ∑ p : P, dot (uVec B p) x ^ 2 = 12 * dot x x + dot (vVec B) x ^ 2 := by
  have h1 : ∀ p : P, dot (uVec B p) x = T x p := fun p => by
    dsimp [uVec]; rw [proj_symm, hx, T_symm]; unfold basisE; rw [dot_basis_left]
  simp_rw [h1]
  have hlhs : ∑ p : P, T x p ^ 2 = dot (T x) (T x) := by simp only [dot, sq]
  rw [hlhs, dot_T_T hp]
  have hV : dot (vVec B) x = ∑ p : P, x p := by dsimp [vVec]; rw [proj_symm, hx]; simp [dot]
  rw [hV, sq]

theorem finrank_range_projLin_137 (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) :
    Module.finrank ℝ (LinearMap.range (projLin B)) = 20 := by
  have hli : LinearIndependent ℝ (colF B) := by
    rw [Fintype.linearIndependent_iff]; intro c hc m
    have h0 : dot (∑ l : L, c l • colF B l) (colF B m) = 0 := by rw [hc, dot_zero_left]
    rw [dot_sum_left] at h0
    have hterm : ∀ l : L, dot (c l • colF B l) (colF B m) = if l = m then c m else 0 := fun l => by
      rw [dot_smul_left, colF_orthonormal B hp hsize hmeet l m]
      by_cases e : l = m
      · subst e; simp
      · simp [e]
    simp_rw [hterm] at h0; simpa using h0
  have hker : LinearMap.ker (projLin B) = Submodule.span ℝ (Set.range (colF B)) := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · intro hx; refine ⟨fun l => dot x (colF B l), ?_⟩
      exact (sub_eq_zero.mp (show x - ∑ l : L, dot x (colF B l) • colF B l = 0 from hx)).symm
    · rintro ⟨c, rfl⟩
      change projLin B (∑ l : L, c l • colF B l) = 0; rw [map_sum]
      apply sum_eq_zero; intro l _; rw [map_smul]
      change c l • proj B (colF B l) = 0; rw [proj_colF B hp hsize hmeet l, smul_zero]
  have hrank := LinearMap.finrank_range_add_finrank_ker (projLin B)
  rw [Module.finrank_pi, hp, hker, finrank_span_eq_card hli, hl] at hrank; omega
end Frame137

end Order12.Deficit19

namespace Order12.Deficit19Roots

open Finset Order12.Deficit19

lemma exists_dot_ne_zero {P : Type*} [Fintype P] (S : Finset (P → ℝ))
    (hne : ∀ v ∈ S, v ≠ 0) :
    ∃ h : P → ℝ, ∀ v ∈ S, dot h v ≠ 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨h, hh⟩ := ih (fun v hv => hne v (mem_insert_of_mem hv))
    by_cases ha : dot h a ≠ 0
    · refine ⟨h, fun v hv => ?_⟩
      rcases mem_insert.mp hv with rfl | hvs
      · exact ha
      · exact hh v hvs
    · push Not at ha
      have ha_pos : 0 < dot a a :=
        lt_of_le_of_ne (dot_self_nonneg a) (Ne.symm fun h0 => hne a (mem_insert_self a s) (dot_self_eq_zero.mp h0))
      let ratio : (P → ℝ) → ℝ := fun v => |dot h v| / (|dot a v| + 1)
      have hratio_pos : ∀ v ∈ s, 0 < ratio v := fun v hv =>
        div_pos (abs_pos.mpr (hh v hv)) (by positivity)
      let ε : ℝ := if hs : s.Nonempty then (s.image ratio).min' (hs.image ratio) / 2 else 1
      have hε_pos : 0 < ε := by
        dsimp [ε]; split_ifs with hs
        · obtain ⟨v, hv, hrv⟩ := mem_image.mp (Finset.min'_mem (s.image ratio) (hs.image ratio))
          rw [← hrv]; linarith [hratio_pos v hv]
        · norm_num
      refine ⟨h + ε • a, fun v hv => ?_⟩
      rcases mem_insert.mp hv with rfl | hvs
      · rw [dot_add_left, dot_smul_left, ha, zero_add]
        exact mul_ne_zero (ne_of_gt hε_pos) (ne_of_gt ha_pos)
      · rw [dot_add_left, dot_smul_left]
        have hs : s.Nonempty := ⟨v, hvs⟩
        have hε_le : ε ≤ ratio v / 2 := by
          dsimp [ε]; rw [dif_pos hs]
          linarith [Finset.min'_le (s.image ratio) (ratio v) (mem_image_of_mem ratio hvs)]
        have hlt : |ε * dot a v| < |dot h v| := by
          rw [abs_mul, abs_of_pos hε_pos]
          have hden : 0 < |dot a v| + 1 := by positivity
          have h1 : ε * |dot a v| ≤ (ratio v / 2) * |dot a v| :=
            mul_le_mul_of_nonneg_right hε_le (abs_nonneg _)
          have h2 : ratio v * |dot a v| < |dot h v| := by
            dsimp [ratio]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
            nlinarith [abs_pos.mpr (hh v hvs)]
          have h3 : 0 < |dot h v| := abs_pos.mpr (hh v hvs)
          nlinarith
        intro h0
        have heq : dot h v = -(ε * dot a v) := by linarith
        rw [heq, abs_neg] at hlt; exact lt_irrefl _ hlt

/- ## Step 2: Finite root system and connected simple (obtuse) basis -/

section SimpleBasis

variable {R P : Type*} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]

lemma int_span_dot_int
    (u : R → P → ℝ) (hint : ∀ p q, ∃ k : ℤ, dot (u p) (u q) = (k : ℝ)) (c d : R → ℤ) :
    ∃ k : ℤ, dot (∑ p, (c p : ℝ) • u p) (∑ q, (d q : ℝ) • u q) = (k : ℝ) := by
  classical
  let g : R → R → ℤ := fun p q => (hint p q).choose
  have hg : ∀ p q, dot (u p) (u q) = (g p q : ℝ) := fun p q => (hint p q).choose_spec
  refine ⟨∑ p : R, ∑ q : R, c p * d q * g p q, ?_⟩
  simp_rw [dot_sum_left, dot_sum_right, dot_smul_left, dot_smul_right, hg]
  push_cast; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

lemma int_span_norm_even
    (u : R → P → ℝ) (hnorm : ∀ p, dot (u p) (u p) = 2)
    (hint : ∀ p q, ∃ k : ℤ, dot (u p) (u q) = (k : ℝ)) (c : R → ℤ) :
    ∃ m : ℤ, dot (∑ p, (c p : ℝ) • u p) (∑ p, (c p : ℝ) • u p) = (2 * m : ℝ) := by
  classical
  let g : R → R → ℤ := fun p q => (hint p q).choose
  have hg : ∀ p q, dot (u p) (u q) = (g p q : ℝ) := fun p q => (hint p q).choose_spec
  have hgsym : ∀ p q, g p q = g q p := fun p q => by
    have : (g p q : ℝ) = (g q p : ℝ) := by rw [← hg, ← hg, dot_comm]
    exact_mod_cast this
  have hgdiag : ∀ p, g p p = 2 := fun p => by
    have : (g p p : ℝ) = 2 := by rw [← hg, hnorm p]
    exact_mod_cast this
  have heven : ∀ s : Finset R, ∃ m : ℤ, ∑ p ∈ s, ∑ q ∈ s, c p * c q * g p q = 2 * m := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | @insert a s has ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + c a * c a + ∑ q ∈ s, c a * c q * g a q, ?_⟩
      rw [sum_insert has]; simp_rw [sum_insert has]
      rw [sum_add_distrib, hm, hgdiag a]
      have hsym_sum : ∑ p ∈ s, c p * c a * g p a = ∑ q ∈ s, c a * c q * g a q :=
        sum_congr rfl fun q _ => by rw [hgsym q a]; ring
      rw [hsym_sum]; ring
  obtain ⟨m, hm⟩ := heven univ
  refine ⟨m, ?_⟩
  simp_rw [dot_sum_left, dot_sum_right, dot_smul_left, dot_smul_right, hg]
  have : (∑ p : R, ∑ q : R, (c p : ℝ) * ((c q : ℝ) * (g p q : ℝ))) =
      ((∑ p : R, ∑ q : R, c p * c q * g p q : ℤ) : ℝ) := by
    push_cast; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  rw [this, hm]; push_cast; ring

theorem exists_connected_simple_basis
    (u : R → P → ℝ) (adj : R → R → Prop)
    (hnorm : ∀ p, dot (u p) (u p) = 2)
    (hgram : ∀ p q, p ≠ q → dot (u p) (u q) = 0 ∨ dot (u p) (u q) = 1)
    (hadj : ∀ p q, adj p q ↔ p ≠ q ∧ dot (u p) (u q) = 1)
    (hconnR : ∀ p q : R, ∃ m, Walk adj m p q) :
    ∃ (m : ℕ) (α : Fin m → P → ℝ),
      LinearIndependent ℝ α ∧
      (∀ i, dot (α i) (α i) = 2) ∧
      (∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1) ∧
      (∀ p : R, ∃ c : Fin m → ℤ, u p = ∑ i : Fin m, (c i : ℝ) • α i) ∧
      (∀ i : Fin m, α i ∈ Submodule.span ℝ (Set.range u)) ∧
      (∀ i j : Fin m, ∃ k, Walk (fun a b : Fin m => a ≠ b ∧ dot (α a) (α b) = -1) k i j) := by
  classical
  have hint_u : ∀ p q : R, ∃ k : ℤ, dot (u p) (u q) = (k : ℝ) := fun p q => by
    by_cases e : p = q
    · subst e; exact ⟨2, by rw [hnorm p]; norm_num⟩
    · rcases hgram p q e with h0 | h1
      · exact ⟨0, by simpa using h0⟩
      · exact ⟨1, by simpa using h1⟩
  let Lset : Set (P → ℝ) := {v | ∃ c : R → ℤ, v = ∑ p, (c p : ℝ) • u p}
  let PhiSet : Set (P → ℝ) := {v ∈ Lset | dot v v = 2}
  have hPhi_dot_bound : ∀ v ∈ PhiSet, ∀ p : R,
      ∃ k : ℤ, dot v (u p) = (k : ℝ) ∧ -2 ≤ k ∧ k ≤ 2 := by
    rintro v ⟨⟨c, rfl⟩, hv2⟩ p
    obtain ⟨k, hk⟩ := int_span_dot_int u hint_u c (fun q => if q = p then 1 else 0)
    have hsum : ∑ q : R, ((if q = p then (1 : ℤ) else 0 : ℤ) : ℝ) • u q = u p := by
      have : ∀ q : R, ((if q = p then (1 : ℤ) else 0 : ℤ) : ℝ) • u q = if q = p then u p else 0 :=
        fun q => by by_cases e : q = p <;> simp [e]
      simp_rw [this]; simp
    rw [hsum] at hk
    have hsq := dot_sq_le (∑ q, (c q : ℝ) • u q) (u p)
    rw [hv2, hnorm p, hk] at hsq
    have hkz : k * k ≤ 4 := by
      have : ((k * k : ℤ) : ℝ) ≤ 4 := by push_cast; nlinarith
      exact_mod_cast this
    refine ⟨k, hk, ?_, ?_⟩ <;> nlinarith
  have hPhi_finite : PhiSet.Finite := by
    let φ : PhiSet → (R → Fin 5) := fun v p =>
      let k := (hPhi_dot_bound v.1 v.2 p).choose
      let hk := (hPhi_dot_bound v.1 v.2 p).choose_spec.2
      ⟨(k + 2).toNat, by omega⟩
    have hφ_inj : Function.Injective φ := by
      intro v1 v2 heq
      apply Subtype.ext
      have hdot_eq : ∀ p : R, dot (v1.1 - v2.1) (u p) = 0 := by
        intro p
        have hp := congrArg Fin.val (congrFun heq p)
        dsimp [φ] at hp
        set k1 := (hPhi_dot_bound v1.1 v1.2 p).choose
        set k2 := (hPhi_dot_bound v2.1 v2.2 p).choose
        have hk1 := (hPhi_dot_bound v1.1 v1.2 p).choose_spec
        have hk2 := (hPhi_dot_bound v2.1 v2.2 p).choose_spec
        have hk_eq : k1 = k2 := by omega
        have h1 : dot v1.1 (u p) = (k1 : ℝ) := hk1.1
        have h2 : dot v2.1 (u p) = (k2 : ℝ) := hk2.1
        rw [dot_sub_left, h1, h2, hk_eq, sub_self]
      obtain ⟨⟨c1, hc1⟩, _⟩ := v1.2
      obtain ⟨⟨c2, hc2⟩, _⟩ := v2.2
      have hdiff_eq : v1.1 - v2.1 = ∑ p, ((c1 p - c2 p : ℤ) : ℝ) • u p := by
        rw [hc1, hc2, ← sum_sub_distrib]
        exact sum_congr rfl fun p _ => by push_cast; rw [sub_smul]
      have hself0 : dot (v1.1 - v2.1) (v1.1 - v2.1) = 0 := by
        conv_lhs => rw [hdiff_eq]
        rw [dot_sum_right]
        exact sum_eq_zero fun p _ => by
          rw [dot_smul_right, ← hdiff_eq, hdot_eq p, mul_zero]
      exact sub_eq_zero.mp (dot_self_eq_zero.mp hself0)
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)
  let Phi : Finset (P → ℝ) := hPhi_finite.toFinset
  have hmem_Phi : ∀ v, v ∈ Phi ↔ v ∈ PhiSet := fun v => Set.Finite.mem_toFinset hPhi_finite
  have hPhi_ne0 : ∀ v ∈ Phi, v ≠ 0 := fun v hv h0 => by
    have h2 := ((hmem_Phi v).mp hv).2; rw [h0, dot_zero_left] at h2; norm_num at h2
  obtain ⟨h, hh⟩ := exists_dot_ne_zero Phi hPhi_ne0
  let PhiPos : Finset (P → ℝ) := Phi.filter fun v => 0 < dot h v
  let Delta : Finset (P → ℝ) := PhiPos.filter fun v => ∀ a ∈ PhiPos, ∀ b ∈ PhiPos, v ≠ a + b
  have hPhi_dot_Phi : ∀ a ∈ Phi, ∀ b ∈ Phi, ∃ k : ℤ, dot a b = (k : ℝ) ∧ -2 ≤ k ∧ k ≤ 2 := by
    intro a ha b hb
    obtain ⟨⟨ca, rfl⟩, ha2⟩ := (hmem_Phi a).mp ha
    obtain ⟨⟨cb, rfl⟩, hb2⟩ := (hmem_Phi b).mp hb
    obtain ⟨k, hk⟩ := int_span_dot_int u hint_u ca cb
    have hsq := dot_sq_le (∑ p, (ca p : ℝ) • u p) (∑ q, (cb q : ℝ) • u q)
    rw [ha2, hb2, hk] at hsq
    have hkz : k * k ≤ 4 := by
      have : ((k * k : ℤ) : ℝ) ≤ 4 := by push_cast; nlinarith
      exact_mod_cast this
    refine ⟨k, hk, ?_, ?_⟩ <;> nlinarith
  have hPhi_sub : ∀ a ∈ Phi, ∀ b ∈ Phi, dot a b = 1 → a - b ∈ Phi := by
    intro a ha b hb h1; rw [hmem_Phi]
    obtain ⟨⟨ca, rfl⟩, ha2⟩ := (hmem_Phi a).mp ha
    obtain ⟨⟨cb, rfl⟩, hb2⟩ := (hmem_Phi b).mp hb
    refine ⟨⟨fun p => ca p - cb p, ?_⟩, ?_⟩
    · rw [← sum_sub_distrib]; exact sum_congr rfl fun p _ => by push_cast; rw [sub_smul]
    · rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm (∑ q, (cb q : ℝ) • u q),
        ha2, hb2, h1]; ring
  have hDelta_obtuse : ∀ a ∈ Delta, ∀ b ∈ Delta, a ≠ b → dot a b = 0 ∨ dot a b = -1 := by
    intro a ha b hb hab
    have haP : a ∈ PhiPos := (mem_filter.mp ha).1
    have hbP : b ∈ PhiPos := (mem_filter.mp hb).1
    have haPhi : a ∈ Phi := (mem_filter.mp haP).1
    have hbPhi : b ∈ Phi := (mem_filter.mp hbP).1
    have ha_pos : 0 < dot h a := (mem_filter.mp haP).2
    have hb_pos : 0 < dot h b := (mem_filter.mp hbP).2
    have ha2 : dot a a = 2 := ((hmem_Phi a).mp haPhi).2
    have hb2 : dot b b = 2 := ((hmem_Phi b).mp hbPhi).2
    obtain ⟨k, hk, hklo, hkhi⟩ := hPhi_dot_Phi a haPhi b hbPhi
    have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h0 : dot (a + b) (a + b) = 0 := by
        rw [dot_add_left, dot_add_right, dot_add_right, dot_comm b a, ha2, hb2, hk]; norm_num
      have hab0 : a + b = 0 := dot_self_eq_zero.mp h0
      have hd0 : dot h (a + b) = 0 := by rw [hab0, dot_zero_right]
      rw [dot_add_right] at hd0; linarith
    · exact Or.inr (by simpa using hk)
    · exact Or.inl (by simpa using hk)
    · exfalso
      have h1 : dot a b = 1 := by simpa using hk
      have hab_mem : a - b ∈ Phi := hPhi_sub a haPhi b hbPhi h1
      have hba_mem : b - a ∈ Phi := hPhi_sub b hbPhi a haPhi (by rw [dot_comm]; exact h1)
      have hne0 := hh (a - b) hab_mem; rw [dot_sub_right] at hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact (mem_filter.mp hb).2 a haP (b - a) (mem_filter.mpr ⟨hba_mem, by rw [dot_sub_right]; linarith⟩) (by abel)
      · exact (mem_filter.mp ha).2 b hbP (a - b) (mem_filter.mpr ⟨hab_mem, by rw [dot_sub_right]; linarith⟩) (by abel)
    · exfalso
      have h0 : dot (a - b) (a - b) = 0 := by
        rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm b a, ha2, hb2, hk]; norm_num
      exact hab (sub_eq_zero.mp (dot_self_eq_zero.mp h0))
  let m := Delta.card
  let e : Fin m ≃ {v // v ∈ Delta} := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let α : Fin m → P → ℝ := fun i => (e i).1
  have hα_mem : ∀ i, α i ∈ Delta := fun i => (e i).2
  have hα_inj : Function.Injective α := fun i j hij => e.injective (Subtype.ext hij)
  have hα_norm : ∀ i, dot (α i) (α i) = 2 := fun i =>
    ((hmem_Phi (α i)).mp (mem_filter.mp (mem_filter.mp (hα_mem i)).1).1).2
  have hα_obtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1 := fun i j hij =>
    hDelta_obtuse (α i) (hα_mem i) (α j) (hα_mem j) (fun heq => hij (hα_inj heq))
  have hα_hpos : ∀ i, 0 < dot h (α i) := fun i => (mem_filter.mp (mem_filter.mp (hα_mem i)).1).2
  have hα_li : LinearIndependent ℝ α := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    let Pos := univ.filter fun i : Fin m => 0 < c i
    let Neg := univ.filter fun i : Fin m => c i < 0
    let wP : P → ℝ := ∑ i ∈ Pos, c i • α i
    let wN : P → ℝ := ∑ j ∈ Neg, (-c j) • α j
    have hw_eq : wP = wN := by
      have hsplit : ∑ i : Fin m, c i • α i = wP - wN := by
        have hpart : ∀ i : Fin m, c i • α i =
            (if 0 < c i then c i • α i else 0) - (if c i < 0 then (-c i) • α i else 0) := by
          intro i; rcases lt_trichotomy (c i) 0 with hlt | heq | hgt
          · rw [if_neg (not_lt.mpr (le_of_lt hlt)), if_pos hlt]; simp [neg_smul]
          · simp [heq]
          · rw [if_pos hgt, if_neg (not_lt.mpr (le_of_lt hgt))]; simp
        rw [sum_congr rfl fun i _ => hpart i, sum_sub_distrib, ← sum_filter, ← sum_filter]
      rw [hsplit] at hc; exact sub_eq_zero.mp hc
    have hdot_le0 : dot wP wN ≤ 0 := by
      dsimp [wP, wN]; rw [dot_sum_left]
      apply sum_nonpos; intro i hi; rw [dot_sum_right]
      apply sum_nonpos; intro j hj; rw [dot_smul_left, dot_smul_right]
      have hci : 0 < c i := (mem_filter.mp hi).2
      have hcj : 0 < -c j := by have := (mem_filter.mp hj).2; linarith
      have hij : i ≠ j := by rintro rfl; linarith
      have hle0 : dot (α i) (α j) ≤ 0 := by rcases hα_obtuse i j hij with h0 | h1 <;> linarith
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hci) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcj) hle0)
    have hwP0 : wP = 0 := by
      apply dot_self_eq_zero.mp
      have hnn := dot_self_nonneg wP
      have h1 : dot wP wP = dot wP wN := by conv_rhs => rw [← hw_eq]
      linarith
    have hwN0 : wN = 0 := hw_eq.symm.trans hwP0
    have hPos_empty : Pos = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro i hi
      have hsum0 : dot h wP = 0 := by rw [hwP0, dot_zero_right]
      dsimp [wP] at hsum0; rw [dot_sum_right] at hsum0
      have hpos_i : 0 < dot h (c i • α i) := by rw [dot_smul_right]; exact mul_pos (mem_filter.mp hi).2 (hα_hpos i)
      have hge := Finset.single_le_sum (f := fun j => dot h (c j • α j))
        (fun j hj => by rw [dot_smul_right]; exact le_of_lt (mul_pos (mem_filter.mp hj).2 (hα_hpos j))) hi
      linarith
    have hNeg_empty : Neg = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro j hj
      have hsum0 : dot h wN = 0 := by rw [hwN0, dot_zero_right]
      dsimp [wN] at hsum0; rw [dot_sum_right] at hsum0
      have hpos_j : 0 < dot h ((-c j) • α j) := by rw [dot_smul_right]; exact mul_pos (by have := (mem_filter.mp hj).2; linarith) (hα_hpos j)
      have hge := Finset.single_le_sum (f := fun k => dot h ((-c k) • α k))
        (fun k hk => by rw [dot_smul_right]; exact le_of_lt (mul_pos (by have := (mem_filter.mp hk).2; linarith) (hα_hpos k))) hj
      linarith
    intro i
    have h1 : ¬ 0 < c i := fun hp => by have : i ∈ Pos := mem_filter.mpr ⟨mem_univ _, hp⟩; rw [hPos_empty] at this; exact notMem_empty i this
    have h2 : ¬ c i < 0 := fun hn => by have : i ∈ Neg := mem_filter.mpr ⟨mem_univ _, hn⟩; rw [hNeg_empty] at this; exact notMem_empty i this
    linarith
  have hPhiPos_span : ∀ n : ℕ, ∀ v ∈ PhiPos, (PhiPos.filter fun w => dot h w < dot h v).card ≤ n →
      ∃ c : Fin m → ℤ, v = ∑ i : Fin m, (c i : ℝ) • α i := by
    intro n; induction n with
    | zero =>
      intro v hv hcard0
      have hvD : v ∈ Delta := by
        refine mem_filter.mpr ⟨hv, fun a ha b hb hveq => ?_⟩
        have hlt : dot h a < dot h v := by rw [hveq, dot_add_right]; linarith [(mem_filter.mp hb).2]
        have hpos : 0 < (PhiPos.filter fun w => dot h w < dot h v).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hlt⟩⟩
        omega
      let i0 := e.symm ⟨v, hvD⟩
      refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
      have hαi0 : α i0 = v := by simp [α, i0]
      have hterm : ∀ i : Fin m, ((if i = i0 then (1 : ℤ) else 0 : ℤ) : ℝ) • α i =
          if i = i0 then α i0 else 0 := fun i => by by_cases h : i = i0 <;> simp [h]
      simp_rw [hterm]; simp [hαi0]
    | succ n ih =>
      intro v hv hcard
      by_cases hvD : v ∈ Delta
      · let i0 := e.symm ⟨v, hvD⟩
        refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
        have hαi0 : α i0 = v := by simp [α, i0]
        have hterm : ∀ i : Fin m, ((if i = i0 then (1 : ℤ) else 0 : ℤ) : ℝ) • α i =
            if i = i0 then α i0 else 0 := fun i => by by_cases h : i = i0 <;> simp [h]
        simp_rw [hterm]; simp [hαi0]
      · simp only [Delta, mem_filter, hv, true_and, not_forall, Classical.not_not] at hvD
        obtain ⟨a, ha, b, hb, hveq⟩ := hvD
        have ha_lt : dot h a < dot h v := by rw [hveq, dot_add_right]; linarith [(mem_filter.mp hb).2]
        have hb_lt : dot h b < dot h v := by rw [hveq, dot_add_right]; linarith [(mem_filter.mp ha).2]
        have hsub_a : (PhiPos.filter fun w => dot h w < dot h a) ⊂ (PhiPos.filter fun w => dot h w < dot h v) :=
          (Finset.ssubset_iff_of_subset fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, lt_trans (mem_filter.mp hw).2 ha_lt⟩).mpr
            ⟨a, mem_filter.mpr ⟨ha, ha_lt⟩, by simp⟩
        have hsub_b : (PhiPos.filter fun w => dot h w < dot h b) ⊂ (PhiPos.filter fun w => dot h w < dot h v) :=
          (Finset.ssubset_iff_of_subset fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, lt_trans (mem_filter.mp hw).2 hb_lt⟩).mpr
            ⟨b, mem_filter.mpr ⟨hb, hb_lt⟩, by simp⟩
        obtain ⟨ca, hca⟩ := ih a ha (by have := card_lt_card hsub_a; omega)
        obtain ⟨cb, hcb⟩ := ih b hb (by have := card_lt_card hsub_b; omega)
        refine ⟨fun i => ca i + cb i, ?_⟩
        rw [hveq, hca, hcb, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by push_cast; rw [add_smul]
  have hu_span : ∀ p : R, ∃ c : Fin m → ℤ, u p = ∑ i : Fin m, (c i : ℝ) • α i := by
    intro p
    have hup_Phi : u p ∈ Phi := by
      rw [hmem_Phi]; refine ⟨⟨fun q => if q = p then 1 else 0, ?_⟩, hnorm p⟩
      have : ∀ q : R, ((if q = p then (1 : ℤ) else 0 : ℤ) : ℝ) • u q = if q = p then u p else 0 :=
        fun q => by by_cases e : q = p <;> simp [e]
      simp_rw [this]; simp
    have hneg_Phi : -u p ∈ Phi := by
      rw [hmem_Phi]; refine ⟨⟨fun q => if q = p then -1 else 0, ?_⟩, by rw [dot_neg_left, dot_neg_right, neg_neg, hnorm p]⟩
      have : ∀ q : R, ((if q = p then (-1 : ℤ) else 0 : ℤ) : ℝ) • u q = if q = p then -u p else 0 :=
        fun q => by by_cases e : q = p <;> simp [e]
      simp_rw [this]; simp
    have hne0 := hh (u p) hup_Phi
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hpos : -u p ∈ PhiPos := mem_filter.mpr ⟨hneg_Phi, by rw [dot_neg_right]; linarith⟩
      obtain ⟨c, hc⟩ := hPhiPos_span PhiPos.card (-u p) hpos (card_le_card (filter_subset _ _))
      refine ⟨fun i => -c i, ?_⟩
      have : u p = -(-u p) := by abel
      rw [this, hc, ← Finset.sum_neg_distrib]
      exact sum_congr rfl fun i _ => by push_cast; rw [neg_smul]
    · exact hPhiPos_span PhiPos.card (u p) (mem_filter.mpr ⟨hup_Phi, hgt⟩) (card_le_card (filter_subset _ _))
  have hα_in_span : ∀ i : Fin m, α i ∈ Submodule.span ℝ (Set.range u) := by
    intro i
    obtain ⟨⟨c, hc⟩, _⟩ := (hmem_Phi (α i)).mp (mem_filter.mp (mem_filter.mp (hα_mem i)).1).1
    rw [hc]; exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let adjD : Fin m → Fin m → Prop := fun i j => i ≠ j ∧ dot (α i) (α j) = -1
  have hconnD : ∀ i j : Fin m, ∃ k, Walk adjD k i j := by
    intro i0 j0
    by_contra hnot
    let C1 : Finset (Fin m) := univ.filter fun x => ∃ k, Walk adjD k i0 x
    let C2 : Finset (Fin m) := univ \ C1
    have hi0C1 : i0 ∈ C1 := mem_filter.mpr ⟨mem_univ _, 0, Walk.nil _⟩
    have hj0C2 : j0 ∈ C2 := mem_sdiff.mpr ⟨mem_univ _, fun h => hnot (mem_filter.mp h).2⟩
    have hcl1 : ∀ a ∈ C1, ∀ b, adjD a b → b ∈ C1 := fun a ha b hab => by
      obtain ⟨k, wk⟩ := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _, k + 1, wk.append (Walk.cons hab (Walk.nil _))⟩
    have horth12 : ∀ a ∈ C1, ∀ b ∈ C2, dot (α a) (α b) = 0 := by
      intro a ha b hb
      have hab : a ≠ b := fun e => (mem_sdiff.mp hb).2 (e ▸ ha)
      rcases hα_obtuse a b hab with h0 | h1
      · exact h0
      · exfalso; exact (mem_sdiff.mp hb).2 (hcl1 a ha b ⟨hab, h1⟩)
    have hint_α : ∀ a b : Fin m, ∃ k : ℤ, dot (α a) (α b) = (k : ℝ) := fun a b => by
      by_cases e : a = b
      · subst e; exact ⟨2, by rw [hα_norm a]; norm_num⟩
      · rcases hα_obtuse a b e with h0 | h1
        · exact ⟨0, by simpa using h0⟩
        · exact ⟨-1, by simpa using h1⟩
    let inC1 : (P → ℝ) → Prop := fun v => ∃ c : Fin m → ℤ, v = ∑ a ∈ C1, (c a : ℝ) • α a
    let inC2 : (P → ℝ) → Prop := fun v => ∃ c : Fin m → ℤ, v = ∑ b ∈ C2, (c b : ℝ) • α b
    have hdot_C1_C2 : ∀ v1 v2, inC1 v1 → inC2 v2 → dot v1 v2 = 0 := by
      rintro _ _ ⟨c1, rfl⟩ ⟨c2, rfl⟩
      rw [dot_sum_left]; exact sum_eq_zero fun a ha => by
        rw [dot_sum_right]; exact sum_eq_zero fun b hb => by
          rw [dot_smul_left, dot_smul_right, horth12 a ha b hb, mul_zero, mul_zero]
    have hsplit_u : ∀ p : R, inC1 (u p) ∨ inC2 (u p) := by
      intro p
      obtain ⟨c, hc⟩ := hu_span p
      let v1 : P → ℝ := ∑ a ∈ C1, (c a : ℝ) • α a
      let v2 : P → ℝ := ∑ b ∈ C2, (c b : ℝ) • α b
      have hup_eq : u p = v1 + v2 := by
        rw [hc]; dsimp [v1, v2]
        have hunion : (univ : Finset (Fin m)) = C1 ∪ C2 := by ext x; simp [C2]
        rw [hunion, sum_union disjoint_sdiff_self_right]
      have hdot12 : dot v1 v2 = 0 := hdot_C1_C2 v1 v2 ⟨c, rfl⟩ ⟨c, rfl⟩
      have hnorm_sum : dot v1 v1 + dot v2 v2 = 2 := by
        have h2 := hnorm p
        rw [hup_eq, dot_add_left, dot_add_right, dot_add_right, dot_comm v2 v1, hdot12] at h2
        linarith
      obtain ⟨m1, hm1⟩ := int_span_norm_even α hα_norm hint_α (fun i => if i ∈ C1 then c i else 0)
      obtain ⟨m2, hm2⟩ := int_span_norm_even α hα_norm hint_α (fun i => if i ∈ C2 then c i else 0)
      have hv1_eq : v1 = ∑ i : Fin m, ((if i ∈ C1 then c i else 0 : ℤ) : ℝ) • α i := by
        dsimp [v1]
        have : ∀ i : Fin m, ((if i ∈ C1 then c i else 0 : ℤ) : ℝ) • α i =
            if i ∈ C1 then (c i : ℝ) • α i else 0 := fun i => by by_cases h : i ∈ C1 <;> simp [h]
        simp_rw [this]; rw [← sum_filter]; congr 1; ext i; simp
      have hv2_eq : v2 = ∑ i : Fin m, ((if i ∈ C2 then c i else 0 : ℤ) : ℝ) • α i := by
        dsimp [v2]
        have : ∀ i : Fin m, ((if i ∈ C2 then c i else 0 : ℤ) : ℝ) • α i =
            if i ∈ C2 then (c i : ℝ) • α i else 0 := fun i => by by_cases h : i ∈ C2 <;> simp [h]
        simp_rw [this]; rw [← sum_filter]; congr 1; ext i; simp
      rw [← hv1_eq] at hm1; rw [← hv2_eq] at hm2
      have hm1_nn : 0 ≤ m1 := by
        have hnn := dot_self_nonneg v1; rw [hm1] at hnn
        have : (0 : ℝ) ≤ (2 * m1 : ℤ) := by exact_mod_cast hnn
        have : (0 : ℤ) ≤ 2 * m1 := by exact_mod_cast this
        omega
      have hm2_nn : 0 ≤ m2 := by
        have hnn := dot_self_nonneg v2; rw [hm2] at hnn
        have : (0 : ℝ) ≤ (2 * m2 : ℤ) := by exact_mod_cast hnn
        have : (0 : ℤ) ≤ 2 * m2 := by exact_mod_cast this
        omega
      have hsum_m : m1 + m2 = 1 := by
        rw [hm1, hm2] at hnorm_sum
        have : ((2 * (m1 + m2) : ℤ) : ℝ) = ((2 : ℤ) : ℝ) := by push_cast; linarith
        have : 2 * (m1 + m2) = 2 := by exact_mod_cast this
        omega
      have hm_cases : m2 = 0 ∨ m1 = 0 := by omega
      rcases hm_cases with rfl | rfl
      · left; have hv20 : v2 = 0 := dot_self_eq_zero.mp (by rw [hm2]; norm_num)
        exact ⟨c, by rw [hup_eq, hv20, add_zero]⟩
      · right; have hv10 : v1 = 0 := dot_self_eq_zero.mp (by rw [hm1]; norm_num)
        exact ⟨c, by rw [hup_eq, hv10, zero_add]⟩
    have hall_or : (∀ p : R, inC1 (u p)) ∨ (∀ p : R, inC2 (u p)) := by
      by_cases hneR : Nonempty R
      · obtain ⟨p0⟩ := hneR
        rcases hsplit_u p0 with h1 | h2
        · left; intro q; obtain ⟨k, wk⟩ := hconnR p0 q
          have hstep : ∀ {n : ℕ} {x y : R}, Walk adj n x y → inC1 (u x) → inC1 (u y) := by
            intro n x y w hx; induction w with
            | nil _ => exact hx
            | @cons t x1 x2 x3 h12 _ ih =>
              apply ih
              rcases hsplit_u x2 with hx2 | hx2
              · exact hx2
              · exfalso
                have hd0 := hdot_C1_C2 (u x1) (u x2) hx hx2
                have h1 := ((hadj x1 x2).mp h12).2; linarith
          exact hstep wk h1
        · right; intro q; obtain ⟨k, wk⟩ := hconnR p0 q
          have hstep : ∀ {n : ℕ} {x y : R}, Walk adj n x y → inC2 (u x) → inC2 (u y) := by
            intro n x y w hx; induction w with
            | nil _ => exact hx
            | @cons t x1 x2 x3 h12 _ ih =>
              apply ih
              rcases hsplit_u x2 with hx2 | hx2
              · exfalso
                have hd0 := hdot_C1_C2 (u x2) (u x1) hx2 hx
                rw [dot_comm] at hd0
                have h1 := ((hadj x1 x2).mp h12).2; linarith
              · exact hx2
          exact hstep wk h2
      · left; intro p; exact False.elim (hneR ⟨p⟩)
    rcases hall_or with hC1 | hC2
    · have h0 : dot (α j0) (α j0) = 0 := by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hα_in_span j0)
        conv_lhs => arg 1; rw [← hc]
        rw [dot_sum_left]
        refine sum_eq_zero fun p _ => ?_
        rw [dot_smul_left]
        have hdot0 : dot (u p) (α j0) = 0 := by
          obtain ⟨cp, hcp⟩ := hC1 p; rw [hcp, dot_sum_left]
          exact sum_eq_zero fun a ha => by rw [dot_smul_left, horth12 a ha j0 hj0C2, mul_zero]
        rw [hdot0, mul_zero]
      linarith [hα_norm j0]
    · have h0 : dot (α i0) (α i0) = 0 := by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hα_in_span i0)
        conv_lhs => arg 1; rw [← hc]
        rw [dot_sum_left]
        refine sum_eq_zero fun p _ => ?_
        rw [dot_smul_left]
        have hdot0 : dot (u p) (α i0) = 0 := by
          obtain ⟨cp, hcp⟩ := hC2 p; rw [hcp, dot_sum_left]
          exact sum_eq_zero fun b hb => by rw [dot_smul_left, dot_comm, horth12 i0 hi0C1 b hb, mul_zero]
        rw [hdot0, mul_zero]
      linarith [hα_norm i0]
  exact ⟨m, α, hα_li, hα_norm, hα_obtuse, hu_span, hα_in_span, hconnD⟩

end SimpleBasis

/- ## Step 3: Positive-definite connected Dynkin diagram classification (m >= 12 => A_m or D_m) -/

section ADEClassify

variable {P : Type*} [Fintype P] {m : ℕ}

/-- Key quadratic positivity lemma: if `c : Fin m → ℝ` is nonzero, then `dot (∑ c_i α_i) (∑ c_i α_i) > 0`.
Furthermore, if `c ≥ 0` everywhere, then any pair `i ≠ j` with `adj i j` contributes `-c_i c_j`,
and all other pairs contribute `≤ 0`. -/
private lemma pos_of_nonzero_comb (α : Fin m → P → ℝ) (hli : LinearIndependent ℝ α)
    (c : Fin m → ℝ) (hne : ∃ i, c i ≠ 0) :
    0 < dot (∑ i : Fin m, c i • α i) (∑ i : Fin m, c i • α i) := by
  have hne0 : ∑ i : Fin m, c i • α i ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hne
    exact hi ((Fintype.linearIndependent_iff.mp hli) c h0 i)
  exact lt_of_le_of_ne (dot_self_nonneg _) (Ne.symm fun h => hne0 (dot_self_eq_zero.mp h))

/-- Upper bound for `dot (∑_{i ∈ S} c i • α i)` using only a chosen subset `E` of ordered adjacent pairs
(actually unordered pairs via `c_i c_j * (-1)`): if `c ≥ 0` on all of `Fin m`, and `E_pairs ⊆ Finset (Fin m × Fin m)`
consists of pairs `(a, b)` with `a ≠ b` and `dot (α a) (α b) = -1`, then
`dot (∑ c_i α_i) ≤ 2 * ∑ c_i^2 - ∑_{(a,b) ∈ E_pairs} c_a * c_b`. -/
private lemma dot_comb_le_of_edges (α : Fin m → P → ℝ)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (c : Fin m → ℝ) (hc_nn : ∀ i, 0 ≤ c i)
    (Ep : Finset (Fin m × Fin m))
    (hEp : ∀ p ∈ Ep, p.1 ≠ p.2 ∧ dot (α p.1) (α p.2) = -1) :
    dot (∑ i : Fin m, c i • α i) (∑ i : Fin m, c i • α i) ≤
      2 * ∑ i : Fin m, c i * c i - ∑ p ∈ Ep, c p.1 * c p.2 := by
  classical
  rw [dot_sum_left]
  simp_rw [dot_sum_right, dot_smul_left, dot_smul_right]
  have hfull : (∑ i : Fin m, ∑ j : Fin m, c i * (c j * dot (α i) (α j))) =
      ∑ p : Fin m × Fin m, c p.1 * c p.2 * dot (α p.1) (α p.2) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hfull]
  let Diag : Finset (Fin m × Fin m) := univ.filter fun p => p.1 = p.2
  have hdisj : Disjoint Diag Ep := Finset.disjoint_left.mpr fun p h1 h2 =>
    (hEp p h2).1 (mem_filter.mp h1).2
  have hrest_nonpos : ∀ p ∈ (univ : Finset (Fin m × Fin m)) \ (Diag ∪ Ep),
      c p.1 * c p.2 * dot (α p.1) (α p.2) ≤ 0 := by
    intro p hp
    have hnotD : p.1 ≠ p.2 := fun e => (mem_sdiff.mp hp).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, e⟩))
    have hd_le0 : dot (α p.1) (α p.2) ≤ 0 := by rcases hobtuse p.1 p.2 hnotD with h0 | h1 <;> linarith
    have hcc : 0 ≤ c p.1 * c p.2 := mul_nonneg (hc_nn p.1) (hc_nn p.2)
    nlinarith
  have hsplit := Finset.sum_sdiff (subset_univ (Diag ∪ Ep))
    (f := fun p : Fin m × Fin m => c p.1 * c p.2 * dot (α p.1) (α p.2))
  have hle_union : ∑ p : Fin m × Fin m, c p.1 * c p.2 * dot (α p.1) (α p.2) ≤
      ∑ p ∈ Diag ∪ Ep, c p.1 * c p.2 * dot (α p.1) (α p.2) := by
    have hsum_rest : ∑ p ∈ univ \ (Diag ∪ Ep), c p.1 * c p.2 * dot (α p.1) (α p.2) ≤ 0 :=
      sum_nonpos hrest_nonpos
    linarith
  rw [sum_union hdisj] at hle_union
  have hDiag_eq : ∑ p ∈ Diag, c p.1 * c p.2 * dot (α p.1) (α p.2) = 2 * ∑ i : Fin m, c i * c i := by
    rw [mul_sum]
    refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => mem_univ _)
      (fun ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 e => by
        have e1 : a1 = b1 := (mem_filter.mp h1).2
        have e2 : a2 = b2 := (mem_filter.mp h2).2
        dsimp at e
        exact Prod.ext e (by rw [← e1, ← e2, e]))
      (fun i _ => ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
      (fun ⟨a, b⟩ h => by
        have e : a = b := (mem_filter.mp h).2
        subst e; rw [hnorm a]; ring)
  have hEp_eq : ∑ p ∈ Ep, c p.1 * c p.2 * dot (α p.1) (α p.2) = -(∑ p ∈ Ep, c p.1 * c p.2) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun p hp => by rw [(hEp p hp).2]; ring
  rw [hDiag_eq, hEp_eq] at hle_union
  linarith

/-- Symmetric helper: given a finite set of distinct vertices `S` with weights `w : Fin m → ℝ` (`≥ 0`, nonzero)
and an undirected edge list `L` (each `(a, b) ∈ L` has `a ≠ b`, `dot (α a) (α b) = -1`, and unordered pairs distinct),
if `2 * ∑ w_i^2 ≤ 2 * ∑_{(a,b) ∈ L} w_a w_b`, contradiction! -/
private lemma contra_of_weighted_edges (α : Fin m → P → ℝ)
    (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (c : Fin m → ℝ) (hc_nn : ∀ i, 0 ≤ c i) (hc_ne : ∃ i, c i ≠ 0)
    (E0 : Finset (Fin m × Fin m))
    (hE0_adj : ∀ p ∈ E0, p.1 ≠ p.2 ∧ dot (α p.1) (α p.2) = -1)
    (hE0_asym : ∀ p ∈ E0, (p.2, p.1) ∉ E0)
    (hineq : ∑ i : Fin m, c i * c i ≤ ∑ p ∈ E0, c p.1 * c p.2) :
    False := by
  classical
  let Erev : Finset (Fin m × Fin m) := E0.image fun p => (p.2, p.1)
  have hdisj : Disjoint E0 Erev := Finset.disjoint_left.mpr fun p h1 h2 => by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h2
    exact hE0_asym q hq h1
  let Ep := E0 ∪ Erev
  have hEp : ∀ p ∈ Ep, p.1 ≠ p.2 ∧ dot (α p.1) (α p.2) = -1 := by
    intro p hp; rcases mem_union.mp hp with h1 | h2
    · exact hE0_adj p h1
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h2
      exact ⟨(hE0_adj q hq).1.symm, by rw [dot_comm]; exact (hE0_adj q hq).2⟩
  have hsum_Ep : ∑ p ∈ Ep, c p.1 * c p.2 = 2 * ∑ p ∈ E0, c p.1 * c p.2 := by
    rw [sum_union hdisj]
    have hrev : ∑ p ∈ Erev, c p.1 * c p.2 = ∑ p ∈ E0, c p.1 * c p.2 :=
      Finset.sum_image (fun p _ q _ h => by simp at h; exact Prod.ext h.2 h.1) |>.trans
        (sum_congr rfl fun p _ => by ring)
    rw [hrev]; ring
  have hpos := pos_of_nonzero_comb α hli c hc_ne
  have hle := dot_comb_le_of_edges α hnorm hobtuse c hc_nn Ep hEp
  rw [hsum_Ep] at hle
  linarith

/-- Helper: given a simple injective cycle `f : Fin k → Fin m` (`k ≥ 3`) in `adjD`, contradiction! -/
private lemma no_cycle_dynkin (α : Fin m → P → ℝ)
    (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    {k : ℕ} (hk : 3 ≤ k) (f : Fin k → Fin m) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin k, dot (α (f i)) (α (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) = -1) :
    False := by
  classical
  let nxt : Fin k → Fin k := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let S : Finset (Fin m) := univ.image f
  let c : Fin m → ℝ := fun v => if v ∈ S then 1 else 0
  let E0 : Finset (Fin m × Fin m) := univ.image fun i : Fin k => (f i, f (nxt i))
  have hnxt_ne : ∀ i : Fin k, i ≠ nxt i := fun i e => by
    have h := congrArg Fin.val e; dsimp [nxt] at h
    by_cases hlt : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at h; omega
  have hnxt_no2 : ∀ i j : Fin k, nxt i = j → nxt j = i → False := fun i j h1 h2 => by
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    dsimp [nxt] at hv1 hv2
    have hlt1 : i.val < k := i.isLt; have hlt2 : j.val < k := j.isLt
    by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi] at hv1; rw [Nat.mod_eq_of_lt hj] at hv2; omega
    · rw [Nat.mod_eq_of_lt hi] at hv1
      have : j.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv2; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt hj] at hv2; omega
    · have h1' : i.val + 1 = k := by omega
      have h2' : j.val + 1 = k := by omega
      rw [h1', Nat.mod_self] at hv1; omega
  refine contra_of_weighted_edges α hli hnorm hobtuse c
    (fun v => by dsimp [c]; split_ifs <;> norm_num)
    ⟨f ⟨0, by omega⟩, by simp [c, S]⟩ E0 ?_ ?_ ?_
  · intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact ⟨fun e => hnxt_ne i (hinj e), hadj i⟩
  · intro p hp hrev
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, hj⟩ := mem_image.mp hrev
    simp only [Prod.mk.injEq] at hj
    exact hnxt_no2 i j (hinj hj.1.symm) (hinj hj.2)
  · have hScard : S.card = k := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hEcard : E0.card = k := by
      rw [card_image_of_injective _ (fun i j h => hinj (congrArg Prod.fst h)), card_univ, Fintype.card_fin]
    have hlhs : ∑ v : Fin m, c v * c v = (k : ℝ) := by
      have : ∀ v : Fin m, c v * c v = if v ∈ S then 1 else 0 := fun v => by dsimp [c]; split_ifs <;> norm_num
      rw [sum_congr rfl fun v _ => this v, sum_boole, filter_mem_eq_inter, univ_inter, hScard]
    have hrhs : ∑ p ∈ E0, c p.1 * c p.2 = (k : ℝ) := by
      have : ∀ p ∈ E0, c p.1 * c p.2 = 1 := fun p hp => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        simp [c, S]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, hEcard]
    rw [hlhs, hrhs]

/-- No vertex in a positive-definite Dynkin diagram has degree `≥ 4` (`D̃_4` obstruction). -/
private lemma deg_le_three_dynkin (α : Fin m → P → ℝ)
    (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (v : Fin m) :
    (univ.filter fun u : Fin m => v ≠ u ∧ dot (α v) (α u) = -1).card ≤ 3 := by
  classical
  by_contra hgt
  set N := univ.filter fun u : Fin m => v ≠ u ∧ dot (α v) (α u) = -1
  have h4 : 4 ≤ N.card := by omega
  obtain ⟨S, hSN, hScard⟩ := Finset.exists_subset_card_eq h4
  have hv_not_S : v ∉ S := fun hvS => (mem_filter.mp (hSN hvS)).2.1 rfl
  let c : Fin m → ℝ := fun x => if x = v then 2 else if x ∈ S then 1 else 0
  let E0 : Finset (Fin m × Fin m) := S.image fun u => (v, u)
  refine contra_of_weighted_edges α hli hnorm hobtuse c
    (fun x => by dsimp [c]; split_ifs <;> norm_num)
    ⟨v, by simp [c]⟩ E0 ?_ ?_ ?_
  · intro p hp; obtain ⟨u, huS, rfl⟩ := mem_image.mp hp; exact (mem_filter.mp (hSN huS)).2
  · intro p hp hrev
    obtain ⟨u, huS, rfl⟩ := mem_image.mp hp
    obtain ⟨w, hwS, hw⟩ := mem_image.mp hrev
    simp only [Prod.mk.injEq] at hw
    exact hv_not_S (hw.1 ▸ huS)
  · have hlhs : ∑ x : Fin m, c x * c x = 8 := by
      have hpart : ∀ x : Fin m, c x * c x = (if x = v then 4 else 0) + (if x ∈ S then 1 else 0) := by
        intro x; by_cases hx : x = v
        · subst hx; simp [c, hv_not_S]; norm_num
        · by_cases hxs : x ∈ S <;> simp [c, hx, hxs]
      rw [sum_congr rfl fun x _ => hpart x, sum_add_distrib, sum_ite_eq', if_pos (mem_univ v),
        sum_boole, filter_mem_eq_inter, univ_inter, hScard]; norm_num
    have hrhs : ∑ p ∈ E0, c p.1 * c p.2 = 8 := by
      have h1 : ∀ p ∈ E0, c p.1 * c p.2 = 2 := fun p hp => by
        obtain ⟨u, huS, rfl⟩ := mem_image.mp hp
        have huv : u ≠ v := fun e => hv_not_S (e ▸ huS)
        simp [c, huv, huS]
      have hEcard : E0.card = 4 := by
        rw [card_image_of_injective _ (fun a b h => by simpa using h), hScard]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, hEcard]; norm_num
    rw [hlhs, hrhs]

/-- At most one vertex in a connected positive-definite Dynkin diagram has degree 3 (`D̃_k` obstruction). -/
private lemma at_most_one_deg3_dynkin (α : Fin m → P → ℝ)
    (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (hconn : ∀ i j : Fin m, ∃ k, Walk (fun a b => a ≠ b ∧ dot (α a) (α b) = -1) k i j)
    (a b : Fin m)
    (ha : (univ.filter fun u : Fin m => a ≠ u ∧ dot (α a) (α u) = -1).card = 3)
    (hb : (univ.filter fun u : Fin m => b ≠ u ∧ dot (α b) (α u) = -1).card = 3) :
    a = b := by
  classical
  by_contra hab
  let adjD : Fin m → Fin m → Prop := fun x y => x ≠ y ∧ dot (α x) (α y) = -1
  have hsym : Symmetric adjD := fun x y ⟨hne, hd⟩ => ⟨hne.symm, by rw [dot_comm]; exact hd⟩
  -- Pick a shortest walk from a to b.
  let t := Nat.find (hconn a b)
  have ht_walk : Walk adjD t a b := Nat.find_spec (hconn a b)
  have ht_min : ∀ k < t, ¬ Walk adjD k a b := fun k hk => Nat.find_min (hconn a b) hk
  have ht_pos : 1 ≤ t := by
    by_contra h0; have ht0 : t = 0 := by omega
    rw [ht0] at ht_walk; cases ht_walk; exact hab rfl
  obtain ⟨f, hf0, hft, hfstep⟩ := ht_walk.toFun
  -- By minimality of t, f is injective!
  have hf_inj : Function.Injective f := by
    have hlt_contra : ∀ i j : Fin (t + 1), f i = f j → i.val < j.val → False := by
      intro i j hij hlt
      have hwalk_prefix : ∀ (k : ℕ) (hk : k ≤ t), Walk adjD k a (f ⟨k, by omega⟩) := by
        intro k; induction k with
        | zero => intro _; have h0 : f ⟨0, by omega⟩ = a := hf0; rw [h0]; exact Walk.nil a
        | succ k ih =>
          intro hk
          exact (ih (by omega)).append (Walk.cons (hfstep ⟨k, by omega⟩) (Walk.nil _))
      have hwalk_suffix : ∀ (k : ℕ) (hk : k ≤ t), Walk adjD (t - k) (f ⟨k, by omega⟩) b := by
        intro k hk
        induction h : t - k generalizing k with
        | zero =>
          have hkt : k = t := by omega
          subst hkt; rw [hft]; exact Walk.nil b
        | succ d ih =>
          have hklt : k < t := by omega
          have hw1 := hfstep ⟨k, hklt⟩
          have hw2 := ih (k + 1) (by omega) (by omega)
          exact Walk.cons hw1 hw2
      have hshort := (hwalk_prefix i.val (by omega)).append (hij ▸ hwalk_suffix j.val (by omega))
      exact ht_min (i.val + (t - j.val)) (by omega) hshort
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact False.elim (hlt_contra i j hij hlt)
    · exact Fin.ext heq
    · exact False.elim (hlt_contra j i hij.symm hgt)
  let Pset : Finset (Fin m) := univ.image f
  have hPcard : Pset.card = t + 1 := by rw [card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]
  have hf1_adj : adjD a (f ⟨1, by omega⟩) := by
    have h0 : f ⟨0, by omega⟩ = a := hf0
    have h := hfstep ⟨0, by omega⟩
    rw [h0] at h; exact h
  have hft1_adj : adjD b (f ⟨t - 1, by omega⟩) := by
    have h := hfstep ⟨t - 1, by omega⟩
    have heq : (⟨t - 1 + 1, by omega⟩ : Fin (t + 1)) = ⟨t, Nat.lt_succ_self t⟩ := by ext; dsimp; omega
    rw [heq, hft] at h; exact hsym h
  -- Any neighbor x of a with x ≠ f 1 is NOT in Pset (else we get a cycle of length ≥ 3!).
  have hnbr_a_off : ∀ x : Fin m, adjD a x → x ≠ f ⟨1, by omega⟩ → x ∉ Pset := by
    intro x hax hx1 hxP
    obtain ⟨idx, _, rfl⟩ := mem_image.mp hxP
    have hidx0 : idx.val ≠ 0 := fun h0 => hax.1 (by rw [← hf0]; congr 1; ext; exact h0.symm)
    have hidx1 : idx.val ≠ 1 := fun h1 => hx1 (by congr 1; ext; exact h1)
    have hidx2 : 2 ≤ idx.val := by omega
    let k := idx.val + 1
    let cyc : Fin k → Fin m := fun r => f ⟨r.val, by omega⟩
    refine no_cycle_dynkin α hli hnorm hobtuse (k := k) (by omega) cyc
      (fun r1 r2 hr => by have h := congrArg Fin.val (hf_inj hr); dsimp at h; exact Fin.ext h) ?_
    intro r
    by_cases hlast : r.val + 1 < k
    · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlast
      have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = f ⟨r.val + 1, by omega⟩ := by
        dsimp [cyc]; congr 1; ext; exact hmod
      rw [hnxt]; exact (hfstep ⟨r.val, by omega⟩).2
    · have hr_eq : r.val = idx.val := by omega
      have hmod : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
      have hcur : cyc r = f idx := by dsimp [cyc]; congr 1; ext; exact hr_eq
      have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = a := by
        dsimp [cyc]; trans f 0
        · congr 1; ext; exact hmod
        · exact hf0
      rw [hcur, hnxt, dot_comm]; exact hax.2
  -- Similarly any neighbor y of b with y ≠ f (t-1) is NOT in Pset!
  have hnbr_b_off : ∀ y : Fin m, adjD b y → y ≠ f ⟨t - 1, by omega⟩ → y ∉ Pset := by
    intro y hby hy1 hyP
    obtain ⟨idx, _, rfl⟩ := mem_image.mp hyP
    have hidxt : idx.val ≠ t := fun ht' => hby.1 (by rw [← hft]; congr 1; ext; exact ht'.symm)
    have hidxt1 : idx.val ≠ t - 1 := fun ht' => hy1 (by congr 1; ext; exact ht')
    have hidx_le : idx.val + 2 ≤ t := by omega
    let k := t - idx.val + 1
    let cyc : Fin k → Fin m := fun r => f ⟨idx.val + r.val, by omega⟩
    refine no_cycle_dynkin α hli hnorm hobtuse (k := k) (by omega) cyc
      (fun r1 r2 hr => by have h := congrArg Fin.val (hf_inj hr); dsimp at h; ext; omega) ?_
    intro r
    by_cases hlast : r.val + 1 < k
    · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlast
      have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = f ⟨idx.val + r.val + 1, by omega⟩ := by
        dsimp [cyc]; congr 1; ext; dsimp; omega
      rw [hnxt]; exact (hfstep ⟨idx.val + r.val, by omega⟩).2
    · have hr_eq : idx.val + r.val = t := by omega
      have hmod : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
      have hcur : cyc r = b := by rw [← hft]; dsimp [cyc]; congr 1; ext; exact hr_eq
      have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = f idx := by
        dsimp [cyc]; congr 1; ext; dsimp; omega
      rw [hcur, hnxt]; exact hby.2
  -- Moreover, no vertex outside Pset can be adjacent to BOTH a and b (else cycle f 0..f t, x, f 0)!
  have hno_common_off : ∀ x : Fin m, x ∉ Pset → adjD a x → adjD b x → False := by
    intro x hxP hax hbx
    let k := t + 2
    let cyc : Fin k → Fin m := fun r => if h : r.val < t + 1 then f ⟨r.val, h⟩ else x
    refine no_cycle_dynkin α hli hnorm hobtuse (k := k) (by omega) cyc ?_ ?_
    · intro r1 r2 hr
      dsimp [cyc] at hr
      split_ifs at hr with h1 h2 h2
      · have h := congrArg Fin.val (hf_inj hr); ext; exact h
      · exact False.elim (hxP (hr ▸ mem_image_of_mem f (mem_univ _)))
      · exact False.elim (hxP (hr.symm ▸ mem_image_of_mem f (mem_univ _)))
      · ext; omega
    · intro r
      by_cases hlt : r.val < t
      · have hcur : cyc r = f ⟨r.val, by omega⟩ := dif_pos (by omega)
        have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = f ⟨r.val + 1, by omega⟩ := by
          have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
          dsimp [cyc]; rw [dif_pos (by omega)]; congr 1; ext; exact hmod
        rw [hcur, hnxt]; exact (hfstep ⟨r.val, hlt⟩).2
      · by_cases hrt : r.val = t
        · have hcur : cyc r = b := by
            dsimp [cyc]; rw [dif_pos (by omega)]
            trans f ⟨t, Nat.lt_succ_self t⟩
            · congr 1; ext; exact hrt
            · exact hft
          have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = x := by
            have hmod : (r.val + 1) % k = t + 1 := by rw [hrt]; exact Nat.mod_eq_of_lt (by omega)
            dsimp [cyc]; rw [dif_neg (by omega)]
          rw [hcur, hnxt]; exact hbx.2
        · have hr1 : r.val = t + 1 := by omega
          have hcur : cyc r = x := dif_neg (by omega)
          have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = a := by
            have hmod : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
            dsimp [cyc]; rw [dif_pos (by omega)]
            trans f 0
            · congr 1; ext; exact hmod
            · exact hf0
          rw [hcur, hnxt, dot_comm]; exact hax.2
  -- Extract the 2 off-path neighbors of a and 2 off-path neighbors of b!
  let Na := (univ.filter fun u => adjD a u).erase (f ⟨1, by omega⟩)
  let Nb := (univ.filter fun u => adjD b u).erase (f ⟨t - 1, by omega⟩)
  have hNa_card : Na.card = 2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hf1_adj⟩), ha]
  have hNb_card : Nb.card = 2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hft1_adj⟩), hb]
  have hdisj_Pa : Disjoint Pset Na := Finset.disjoint_left.mpr fun x hxP hxNa =>
    hnbr_a_off x (mem_filter.mp (mem_erase.mp hxNa).2).2 (mem_erase.mp hxNa).1 hxP
  have hdisj_Pb : Disjoint Pset Nb := Finset.disjoint_left.mpr fun y hyP hyNb =>
    hnbr_b_off y (mem_filter.mp (mem_erase.mp hyNb).2).2 (mem_erase.mp hyNb).1 hyP
  have hdisj_ab : Disjoint Na Nb := Finset.disjoint_left.mpr fun x hxa hxb =>
    hno_common_off x (fun hP => Finset.disjoint_left.mp hdisj_Pa hP hxa)
      (mem_filter.mp (mem_erase.mp hxa).2).2 (mem_filter.mp (mem_erase.mp hxb).2).2
  -- Put weight 2 on Pset, weight 1 on Na ∪ Nb, weight 0 elsewhere!
  let c : Fin m → ℝ := fun v => if v ∈ Pset then 2 else if v ∈ Na ∪ Nb then 1 else 0
  let EpPath : Finset (Fin m × Fin m) := univ.image fun i : Fin t =>
    (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  let Ea : Finset (Fin m × Fin m) := Na.image fun x => (a, x)
  let Eb : Finset (Fin m × Fin m) := Nb.image fun y => (b, y)
  let E0 := EpPath ∪ Ea ∪ Eb
  have haP : a ∈ Pset := hf0 ▸ mem_image_of_mem f (mem_univ _)
  have hbP : b ∈ Pset := hft ▸ mem_image_of_mem f (mem_univ _)
  have hdisj_Epa : Disjoint EpPath Ea := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨x, hxNa, hx⟩ := mem_image.mp hp2
    simp only [Prod.mk.injEq] at hx
    have hxP : x ∈ Pset := hx.2 ▸ mem_image_of_mem f (mem_univ _)
    exact Finset.disjoint_left.mp hdisj_Pa hxP hxNa
  have hdisj_Epb : Disjoint (EpPath ∪ Ea) Eb := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    obtain ⟨y, hyNb, rfl⟩ := mem_image.mp hp2
    rcases mem_union.mp hp1 with h1 | h2
    · obtain ⟨i, _, hi⟩ := mem_image.mp h1
      simp only [Prod.mk.injEq] at hi
      have hyP : y ∈ Pset := hi.2 ▸ mem_image_of_mem f (mem_univ _)
      exact Finset.disjoint_left.mp hdisj_Pb hyP hyNb
    · obtain ⟨x, hxNa, hx⟩ := mem_image.mp h2
      simp only [Prod.mk.injEq] at hx
      exact Finset.disjoint_left.mp hdisj_ab hxNa (hx.2 ▸ hyNb)
  refine contra_of_weighted_edges α hli hnorm hobtuse c
    (fun v => by dsimp [c]; split_ifs <;> norm_num)
    ⟨a, by simp [c, haP]⟩ E0 ?_ ?_ ?_
  · intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · rcases mem_union.mp hp1 with h1 | h2
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h1; exact hfstep i
      · obtain ⟨x, hxNa, rfl⟩ := mem_image.mp h2; exact (mem_filter.mp (mem_erase.mp hxNa).2).2
    · obtain ⟨y, hyNb, rfl⟩ := mem_image.mp hp2; exact (mem_filter.mp (mem_erase.mp hyNb).2).2
  · intro p hp hrev
    have hnotin_rev : ∀ q ∈ E0, (q.2, q.1) ∉ E0 := by
      intro q hq hqr
      rcases mem_union.mp hq with hq1 | hq2
      · rcases mem_union.mp hq1 with h1 | h2
        · obtain ⟨i, _, rfl⟩ := mem_image.mp h1
          rcases mem_union.mp hqr with hr1 | hr2
          · rcases mem_union.mp hr1 with hr11 | hr12
            · obtain ⟨j, _, hj⟩ := mem_image.mp hr11
              simp only [Prod.mk.injEq] at hj
              have h1' := congrArg Fin.val (hf_inj hj.1)
              have h2' := congrArg Fin.val (hf_inj hj.2)
              dsimp at h1' h2'; omega
            · obtain ⟨x, hxNa, hx⟩ := mem_image.mp hr12
              simp only [Prod.mk.injEq] at hx
              have hxP : x ∈ Pset := hx.2 ▸ mem_image_of_mem f (mem_univ _)
              exact Finset.disjoint_left.mp hdisj_Pa hxP hxNa
          · obtain ⟨y, hyNb, hy⟩ := mem_image.mp hr2
            simp only [Prod.mk.injEq] at hy
            have hyP : y ∈ Pset := hy.2 ▸ mem_image_of_mem f (mem_univ _)
            exact Finset.disjoint_left.mp hdisj_Pb hyP hyNb
        · obtain ⟨x, hxNa, rfl⟩ := mem_image.mp h2
          rcases mem_union.mp hqr with hr1 | hr2
          · rcases mem_union.mp hr1 with hr11 | hr12
            · obtain ⟨j, _, hj⟩ := mem_image.mp hr11
              simp only [Prod.mk.injEq] at hj
              have hxP : x ∈ Pset := hj.1 ▸ mem_image_of_mem f (mem_univ _)
              exact Finset.disjoint_left.mp hdisj_Pa hxP hxNa
            · obtain ⟨x', _, hx'⟩ := mem_image.mp hr12
              simp only [Prod.mk.injEq] at hx'
              exact Finset.disjoint_left.mp hdisj_Pa (hx'.1 ▸ haP) hxNa
          · obtain ⟨y, _, hy⟩ := mem_image.mp hr2
            simp only [Prod.mk.injEq] at hy
            exact Finset.disjoint_left.mp hdisj_Pa (hy.1 ▸ hbP) hxNa
      · obtain ⟨y, hyNb, rfl⟩ := mem_image.mp hq2
        rcases mem_union.mp hqr with hr1 | hr2
        · rcases mem_union.mp hr1 with hr11 | hr12
          · obtain ⟨j, _, hj⟩ := mem_image.mp hr11
            simp only [Prod.mk.injEq] at hj
            have hyP : y ∈ Pset := hj.1 ▸ mem_image_of_mem f (mem_univ _)
            exact Finset.disjoint_left.mp hdisj_Pb hyP hyNb
          · obtain ⟨x', _, hx'⟩ := mem_image.mp hr12
            simp only [Prod.mk.injEq] at hx'
            exact Finset.disjoint_left.mp hdisj_Pb (hx'.1 ▸ haP) hyNb
        · obtain ⟨y', _, hy'⟩ := mem_image.mp hr2
          simp only [Prod.mk.injEq] at hy'
          exact Finset.disjoint_left.mp hdisj_Pb (hy'.1 ▸ hbP) hyNb
    exact hnotin_rev p hp hrev
  · have hlhs : ∑ v : Fin m, c v * c v = 4 * (t : ℝ) + 8 := by
      have hdisj_Pab : Disjoint Pset (Na ∪ Nb) := Finset.disjoint_union_right.mpr ⟨hdisj_Pa, hdisj_Pb⟩
      have hpart : ∀ v : Fin m, c v * c v = (if v ∈ Pset then 4 else 0) + (if v ∈ Na ∪ Nb then 1 else 0) := by
        intro v; by_cases hvP : v ∈ Pset
        · have hvN : v ∉ Na ∪ Nb := Finset.disjoint_left.mp hdisj_Pab hvP
          dsimp [c]; rw [if_pos hvP, if_pos hvP, if_neg hvN]; norm_num
        · by_cases hvN : v ∈ Na ∪ Nb
          · simp only [c, hvP, hvN, ↓reduceIte]; norm_num
          · simp only [c, hvP, hvN, ↓reduceIte]; norm_num
      rw [sum_congr rfl fun v _ => hpart v, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
        sum_boole, filter_mem_eq_inter, univ_inter, filter_mem_eq_inter, univ_inter,
        hPcard, card_union_of_disjoint hdisj_ab, hNa_card, hNb_card]
      push_cast; ring
    have hrhs : ∑ p ∈ E0, c p.1 * c p.2 = 4 * (t : ℝ) + 8 := by
      rw [sum_union hdisj_Epb, sum_union hdisj_Epa]
      have hEp_sum : ∑ p ∈ EpPath, c p.1 * c p.2 = 4 * (t : ℝ) := by
        have hval : ∀ p ∈ EpPath, c p.1 * c p.2 = 4 := fun p hp => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hp
          have h1 : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∈ Pset := mem_image_of_mem f (mem_univ _)
          have h2 : f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ∈ Pset := mem_image_of_mem f (mem_univ _)
          dsimp [c]; rw [if_pos h1, if_pos h2]; norm_num
        have hcard : EpPath.card = t := by
          rw [card_image_of_injective _ (fun i j h => by
            have := congrArg Fin.val (hf_inj (congrArg Prod.fst h)); dsimp at this; ext; exact this),
            card_univ, Fintype.card_fin]
        rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, hcard]; ring
      have hEa_sum : ∑ p ∈ Ea, c p.1 * c p.2 = 4 := by
        have hval : ∀ p ∈ Ea, c p.1 * c p.2 = 2 := fun p hp => by
          obtain ⟨x, hxNa, rfl⟩ := mem_image.mp hp
          have hxP : x ∉ Pset := Finset.disjoint_left.mp hdisj_Pa.symm hxNa
          dsimp [c]; rw [if_pos haP, if_neg hxP, if_pos (mem_union_left Nb hxNa)]; norm_num
        have hcard : Ea.card = 2 := by rw [card_image_of_injective _ (fun x y h => by simpa using h), hNa_card]
        rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, hcard]; norm_num
      have hEb_sum : ∑ p ∈ Eb, c p.1 * c p.2 = 4 := by
        have hval : ∀ p ∈ Eb, c p.1 * c p.2 = 2 := fun p hp => by
          obtain ⟨y, hyNb, rfl⟩ := mem_image.mp hp
          have hyP : y ∉ Pset := Finset.disjoint_left.mp hdisj_Pb.symm hyNb
          dsimp [c]; rw [if_pos hbP, if_neg hyP, if_pos (mem_union_right Na hyNb)]; norm_num
        have hcard : Eb.card = 2 := by rw [card_image_of_injective _ (fun x y h => by simpa using h), hNb_card]
        rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, hcard]; norm_num
      rw [hEp_sum, hEa_sum, hEb_sum]; ring
    rw [hlhs, hrhs]

end ADEClassify

/- Step 4: Tree arm decomposition, Ẽ_6/Ẽ_7/Ẽ_8 exclusions, A_m/D_m embedding, and unsigned edge model -/

namespace ADEModel

open Order12.Deficit19Roots

/-- Given an injective path `p : List (Fin m)` in `adjD` (starting with `p.head`, every vertex after
the first having degree `≤ 2` in `adjD`), extend greedily to a maximal simple path whose tail has
no neighbors outside the path (hence has degree 1 if `p.length ≥ 2`). -/
private lemma extend_simple_path {m : ℕ} (adjD : Fin m → Fin m → Prop) [DecidableRel adjD]
    (h_irrefl : ∀ x, ¬ adjD x x)
    (p : List (Fin m)) (hne : p ≠ []) (hnodup : p.Nodup)
    (hchain : ∀ i (hi : i + 1 < p.length), adjD (p[i]'(by omega)) (p[i + 1]'hi)) :
    ∃ (q : List (Fin m)) (hqlen : p.length ≤ q.length), q.Nodup ∧
      (∀ i (hi : i < p.length), q[i]'(Nat.lt_of_lt_of_le hi hqlen) = p[i]'hi) ∧
      (∀ i (hi : i + 1 < q.length), adjD (q[i]'(by omega)) (q[i + 1]'hi)) ∧
      (∀ y : Fin m, adjD (q[q.length - 1]'(by have := List.length_pos_iff.mpr hne; omega)) y → y ∈ q) := by
  classical
  suffices h : ∀ rem : ℕ, ∀ p : List (Fin m), m - p.length ≤ rem → (hne : p ≠ []) → p.Nodup →
      (∀ i (hi : i + 1 < p.length), adjD (p[i]'(by omega)) (p[i + 1]'hi)) →
      ∃ (q : List (Fin m)) (hqlen : p.length ≤ q.length), q.Nodup ∧
        (∀ i (hi : i < p.length), q[i]'(Nat.lt_of_lt_of_le hi hqlen) = p[i]'hi) ∧
        (∀ i (hi : i + 1 < q.length), adjD (q[i]'(by omega)) (q[i + 1]'hi)) ∧
        (∀ y : Fin m, adjD (q[q.length - 1]'(by have := List.length_pos_iff.mpr hne; omega)) y → y ∈ q) by
    exact h (m - p.length) p (le_refl _) hne hnodup hchain
  intro rem
  induction rem with
  | zero =>
    intro p hrem hne hnodup hchain
    have hplen : p.length ≤ m := by
      have hcard := List.toFinset_card_of_nodup hnodup
      have hle : p.toFinset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      rw [Fintype.card_fin] at hle; omega
    have hpeq : p.length = m := by omega
    refine ⟨p, le_refl _, hnodup, fun _ _ => rfl, hchain, fun y _ => ?_⟩
    have huniv : p.toFinset = univ := Finset.eq_univ_of_card p.toFinset (by rw [List.toFinset_card_of_nodup hnodup, Fintype.card_fin, hpeq])
    exact List.mem_toFinset.mp (huniv ▸ mem_univ y)
  | succ rem ih =>
    intro p hrem hne hnodup hchain
    have hpos : 0 < p.length := List.length_pos_iff.mpr hne
    let last := p[p.length - 1]'(by omega)
    by_cases hex : ∃ y : Fin m, adjD last y ∧ y ∉ p
    · obtain ⟨y, hly, hynot⟩ := hex
      let p' := p ++ [y]
      have hp'len : p'.length = p.length + 1 := by simp [p']
      have hp'nodup : p'.Nodup := List.nodup_append.mpr ⟨hnodup, List.nodup_singleton y, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun e => hynot (e ▸ ha)⟩
      have hp'chain : ∀ i (hi : i + 1 < p'.length), adjD (p'[i]'(by omega)) (p'[i + 1]'hi) := by
        intro i hi
        by_cases hlt : i + 1 < p.length
        · simp only [p', List.getElem_append_left (by omega : i < p.length), List.getElem_append_left hlt]
          exact hchain i hlt
        · have hi_eq : i = p.length - 1 := by omega
          simp only [p', List.getElem_append_left (by omega : i < p.length),
            List.getElem_append_right (by omega : p.length ≤ i + 1)]
          have hidx0 : i + 1 - p.length = 0 := by omega
          have hgety : ([y] : List (Fin m))[i + 1 - p.length]'(by simp [hidx0]) = y := by simp [hidx0]
          have hgetl : p[i]'(by omega) = last := by dsimp [last]; congr 1
          rw [hgetl, hgety]; exact hly
      have hplen : p'.length ≤ m := by
        have hcard := List.toFinset_card_of_nodup hp'nodup
        have hle : p'.toFinset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle; omega
      obtain ⟨q, hqlen, hqnodup, hqpref, hqchain, hqmax⟩ :=
        ih p' (by omega) (by simp [p']) hp'nodup hp'chain
      refine ⟨q, by omega, hqnodup, fun i hi => ?_, hqchain, hqmax⟩
      rw [hqpref i (by omega)]
      simp [p', List.getElem_append_left hi]
    · push Not at hex
      exact ⟨p, le_refl _, hnodup, fun _ _ => rfl, hchain, hex⟩

/-- In an acyclic graph, if `q` is a simple path (`q.length ≥ 2`) and `y ∈ q` is adjacent to the last
vertex `q[q.length - 1]`, then `y` MUST be the predecessor `q[q.length - 2]`! -/
private lemma last_nbr_is_pred {P : Type*} [Fintype P] {m : ℕ}
    (α : Fin m → P → ℝ) (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (q : List (Fin m)) (hlen : 2 ≤ q.length) (hnodup : q.Nodup)
    (hchain : ∀ i (hi : i + 1 < q.length), q[i]'(by omega) ≠ q[i + 1]'hi ∧ dot (α (q[i]'(by omega))) (α (q[i + 1]'hi)) = -1)
    (y : Fin m) (hyq : y ∈ q)
    (hyadj : q[q.length - 1]'(by omega) ≠ y ∧ dot (α (q[q.length - 1]'(by omega))) (α y) = -1) :
    y = q[q.length - 2]'(by omega) := by
  obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hyq
  by_contra hne_pred
  have hidx_ne_last : idx ≠ q.length - 1 := fun e => hyadj.1 (by congr 1; exact e.symm)
  have hidx_ne_pred : idx ≠ q.length - 2 := fun e => hne_pred (by congr 1)
  have hidx_le : idx + 2 ≤ q.length - 1 := by omega
  let k := q.length - idx
  have hk3 : 3 ≤ k := by omega
  let cyc : Fin k → Fin m := fun r => q[idx + r.val]'(by omega)
  have hinj : Function.Injective cyc := fun r1 r2 hr => by
    have h := (List.Nodup.getElem_inj_iff hnodup).mp hr
    ext; omega
  refine Order12.Deficit19Roots.no_cycle_dynkin α hli hnorm hobtuse hk3 cyc hinj ?_
  intro r
  by_cases hlast : r.val + 1 < k
  · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt hlast
    have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = q[idx + r.val + 1]'(by omega) := by
      dsimp [cyc]; congr 1; omega
    rw [hnxt]; exact (hchain (idx + r.val) (by omega)).2
  · have hr_eq : idx + r.val = q.length - 1 := by omega
    have hmod : (r.val + 1) % k = 0 := by rw [show r.val + 1 = k by omega, Nat.mod_self]
    have hcur : cyc r = q[q.length - 1]'(by omega) := by dsimp [cyc]; congr 1
    have hnxt : cyc ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = q[idx]'hidx_lt := by
      dsimp [cyc]; congr 1; omega
    rw [hcur, hnxt]; exact hyadj.2

/-- Explicit weighted-edge exclusion of the 3 affine tripods `Ẽ_6` (`(2,2,2)`), `Ẽ_7` (`(1,3,3)`),
and `Ẽ_8` (`(1,2,5)`). Given `t` distinct vertices `v : Fin t → Fin m` and weights `w : Fin t → ℝ` (`≥ 0`),
and `e : Fin (t - 1) → Fin t × Fin t` encoding `t - 1` directed edges `(a, b)` with `a < b`,
if `∑ w_i^2 ≤ ∑ w_{a} w_{b}`, contradiction! -/
private lemma contra_of_indexed_tree {P : Type*} [Fintype P] {m t : ℕ}
    (α : Fin m → P → ℝ) (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (v : Fin t → Fin m) (hv_inj : Function.Injective v)
    (w : Fin t → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_ne : ∃ i, w i ≠ 0)
    (edges : List (Fin t × Fin t))
    (hedges_lt : ∀ p ∈ edges, p.1.val < p.2.val)
    (hedges_nodup : edges.Nodup)
    (hedges_adj : ∀ p ∈ edges, dot (α (v p.1)) (α (v p.2)) = -1)
    (hineq : ∑ i : Fin t, w i * w i ≤ (edges.map fun p => w p.1 * w p.2).sum) :
    False := by
  classical
  let c : Fin m → ℝ := fun x => if h : ∃ i : Fin t, v i = x then w h.choose else 0
  have hc_v : ∀ i : Fin t, c (v i) = w i := fun i => by
    dsimp [c]; rw [dif_pos ⟨i, rfl⟩]; congr 1
    exact hv_inj (Exists.choose_spec (⟨i, rfl⟩ : ∃ j : Fin t, v j = v i))
  let E0 : Finset (Fin m × Fin m) := (edges.map fun p => (v p.1, v p.2)).toFinset
  have hmap_inj : Function.Injective (fun p : Fin t × Fin t => (v p.1, v p.2)) :=
    fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (hv_inj h.1) (hv_inj h.2)
  have hE0_nodup : (edges.map fun p => (v p.1, v p.2)).Nodup :=
    List.Nodup.map hmap_inj hedges_nodup
  obtain ⟨i0, hi0⟩ := hw_ne
  refine Order12.Deficit19Roots.contra_of_weighted_edges α hli hnorm hobtuse c
    (fun x => by dsimp [c]; split_ifs with h; exact hw_nn h.choose; norm_num)
    ⟨v i0, by rw [hc_v i0]; exact hi0⟩ E0 ?_ ?_ ?_
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact ⟨fun e => by have := congrArg Fin.val (hv_inj e); have := hedges_lt p hp; omega, hedges_adj p hp⟩
  · intro q hq hrev
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨p2, hp2, h2⟩ := List.mem_map.mp (List.mem_toFinset.mp hrev)
    simp only [Prod.mk.injEq] at h2
    have hlt1 := hedges_lt p1 hp1; have hlt2 := hedges_lt p2 hp2
    have e1 := congrArg Fin.val (hv_inj h2.1); have e2 := congrArg Fin.val (hv_inj h2.2)
    omega
  · have hlhs : ∑ x : Fin m, c x * c x = ∑ i : Fin t, w i * w i := by
      have hsupp : ∀ x : Fin m, x ∉ (univ.image v) → c x * c x = 0 := fun x hx => by
        dsimp [c]; rw [dif_neg (fun ⟨i, hi⟩ => hx (hi ▸ mem_image_of_mem v (mem_univ i)))]; norm_num
      rw [← sum_subset (subset_univ (univ.image v)) (fun x _ hx => hsupp x hx)]
      rw [sum_image (fun i _ j _ h => hv_inj h)]
      exact sum_congr rfl fun i _ => by rw [hc_v i]
    have hrhs : ∑ q ∈ E0, c q.1 * c q.2 = (edges.map fun p => w p.1 * w p.2).sum := by
      dsimp [E0]
      rw [List.sum_toFinset _ hE0_nodup, List.map_map]
      congr 1; apply List.map_congr_left; intro p _; dsimp; rw [hc_v p.1, hc_v p.2]
    rw [hlhs, hrhs]; exact hineq

set_option maxHeartbeats 4000000 in
/-- Full ADE integral coordinate model for any connected positive-definite Dynkin diagram
of size `12 ≤ m`: produces `emb : Fin m → Fin (m + 1) → ℤ` matching the exact Gram matrix! -/
theorem dynkin_integral_model {P : Type*} [Fintype P] {m : ℕ} (hm : 12 ≤ m)
    (α : Fin m → P → ℝ) (hli : LinearIndependent ℝ α)
    (hnorm : ∀ i, dot (α i) (α i) = 2)
    (hobtuse : ∀ i j, i ≠ j → dot (α i) (α j) = 0 ∨ dot (α i) (α j) = -1)
    (hconn : ∀ i j : Fin m, ∃ k, Walk (fun a b => a ≠ b ∧ dot (α a) (α b) = -1) k i j) :
    ∃ emb : Fin m → Fin (m + 1) → ℤ,
      ∀ i j : Fin m, dot (α i) (α j) = ∑ k : Fin (m + 1), (emb i k : ℝ) * (emb j k : ℝ) := by
  classical
  let adjD : Fin m → Fin m → Prop := fun a b => a ≠ b ∧ dot (α a) (α b) = -1
  have hsym : Symmetric adjD := fun a b ⟨hne, hd⟩ => ⟨hne.symm, by rw [dot_comm]; exact hd⟩
  have hirr : ∀ x, ¬ adjD x x := fun x h => h.1 rfl
  have hdeg_le3 : ∀ v : Fin m, (univ.filter (adjD v)).card ≤ 3 :=
    Order12.Deficit19Roots.deg_le_three_dynkin α hli hnorm hobtuse
  -- Helper: any nonempty subset S ⊆ Fin m closed under adjD equals univ.
  have hclosed_univ : ∀ (S : Finset (Fin m)), S.Nonempty →
      (∀ a ∈ S, ∀ b, adjD a b → b ∈ S) → S = univ := by
    intro S ⟨a0, ha0⟩ hcl
    ext x; simp only [mem_univ, iff_true]
    obtain ⟨k, wk⟩ := hconn a0 x
    have hwalk : ∀ {n : ℕ} {a b : Fin m}, Walk adjD n a b → a ∈ S → b ∈ S := by
      intro n a b w ha; induction w with
      | nil _ => exact ha
      | @cons _ x y _ hxy _ ih => exact ih (hcl x ha y hxy)
    exact hwalk wk ha0
  -- Helper: given a path q whose internal vertices all have deg ≤ 2 and last vertex has no nbr outside q,
  -- if q.length ≥ 2 and q[0] also has no nbr outside q, then q.toFinset = univ!
  -- Split on whether there exists a vertex of degree 3.
  by_cases hdeg3 : ∃ c : Fin m, (univ.filter (adjD c)).card = 3
  · -- Case D_m: unique degree-3 vertex c!
    obtain ⟨c, hc3⟩ := hdeg3
    have hdeg_other : ∀ v : Fin m, v ≠ c → (univ.filter (adjD v)).card ≤ 2 := by
      intro v hvc
      have hle := hdeg_le3 v
      have hne3 : (univ.filter (adjD v)).card ≠ 3 := fun h3 =>
        hvc (Order12.Deficit19Roots.at_most_one_deg3_dynkin α hli hnorm hobtuse hconn v c h3 hc3)
      omega
    -- Enumerate the 3 neighbors of c.
    let Nc := univ.filter (adjD c)
    let eN : Fin 3 ≃ {x : Fin m // x ∈ Nc} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hc3)).symm
    let nbr : Fin 3 → Fin m := fun r => (eN r).1
    have hnbr_adj : ∀ r : Fin 3, adjD c (nbr r) := fun r => (mem_filter.mp (eN r).2).2
    have hnbr_inj : Function.Injective nbr := fun r1 r2 h => eN.injective (Subtype.ext h)
    -- Extend each [c, nbr r] to a maximal simple path arm r.
    have harm_ex : ∀ r : Fin 3, ∃ (q : List (Fin m)) (hqlen : 2 ≤ q.length), q.Nodup ∧
        q[0]'(by omega) = c ∧ q[1]'(by omega) = nbr r ∧
        (∀ i (hi : i + 1 < q.length), adjD (q[i]'(by omega)) (q[i + 1]'hi)) ∧
        (∀ y : Fin m, adjD (q[q.length - 1]'(by omega)) y → y ∈ q) := by
      intro r
      have hnd : ([c, nbr r] : List (Fin m)).Nodup := by simp [(hnbr_adj r).1]
      have hch : ∀ i (hi : i + 1 < ([c, nbr r] : List (Fin m)).length),
          adjD ([c, nbr r][i]'(by omega)) ([c, nbr r][i + 1]'hi) := by
        intro i hi; simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0; exact hnbr_adj r
      obtain ⟨q, hqlen, hqnd, hqpref, hqch, hqmax⟩ :=
        extend_simple_path adjD hirr [c, nbr r] (by simp) hnd hch
      exact ⟨q, by simpa using hqlen, hqnd, by simpa using hqpref 0 (by simp),
        by simpa using hqpref 1 (by simp), hqch, hqmax⟩
    let arm : Fin 3 → List (Fin m) := fun r => (harm_ex r).choose
    have harm_len : ∀ r : Fin 3, 2 ≤ (arm r).length := fun r => (harm_ex r).choose_spec.choose
    have harm_spec : ∀ r : Fin 3, (arm r).Nodup ∧
        (arm r)[0]'(by have := harm_len r; omega) = c ∧
        (arm r)[1]'(by have := harm_len r; omega) = nbr r ∧
        (∀ i (hi : i + 1 < (arm r).length), adjD ((arm r)[i]'(by omega)) ((arm r)[i + 1]'hi)) ∧
        (∀ y : Fin m, adjD ((arm r)[(arm r).length - 1]'(by have := harm_len r; omega)) y → y ∈ arm r) :=
      fun r => (harm_ex r).choose_spec.choose_spec
    -- Also bundle harm_spec with harm_len via a single wrapper so all existing projections (.1, .2.1, etc.) work identically!
    have harm_all : ∀ r : Fin 3, (arm r).length ≥ 2 ∧ (arm r).Nodup ∧
        (arm r)[0]'(by have := harm_len r; omega) = c ∧
        (arm r)[1]'(by have := harm_len r; omega) = nbr r ∧
        (∀ i (hi : i + 1 < (arm r).length), adjD ((arm r)[i]'(by omega)) ((arm r)[i + 1]'hi)) ∧
        (∀ y : Fin m, adjD ((arm r)[(arm r).length - 1]'(by have := harm_len r; omega)) y → y ∈ arm r) :=
      fun r => ⟨harm_len r, harm_spec r⟩
    have harm_closed : ∀ r : Fin 3, ∀ i (hi : 1 ≤ i) (hlt : i < (arm r).length),
        ∀ y : Fin m, adjD ((arm r)[i]'hlt) y → y ∈ arm r := by
      intro r i hi hlt y hy
      have hlen := (harm_all r).1
      have hnd := (harm_all r).2.1
      have hc0 := (harm_all r).2.2.1
      have hch := (harm_all r).2.2.2.2.1
      have hmax := (harm_all r).2.2.2.2.2
      by_cases hlast : i = (arm r).length - 1
      · subst hlast; exact hmax y hy
      · have hne_c : (arm r)[i]'hlt ≠ c := by
          rw [← hc0]; intro e
          have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
        have hdeg2 := hdeg_other _ hne_c
        let prev := (arm r)[i - 1]'(by omega)
        let next := (arm r)[i + 1]'(by omega)
        have hprev_adj : adjD ((arm r)[i]'hlt) prev := by
          have h := hch (i - 1) (by omega)
          have heq : (arm r)[i - 1 + 1]'(by omega) = (arm r)[i]'hlt := by congr 1; omega
          rw [heq] at h; exact hsym h
        have hnext_adj : adjD ((arm r)[i]'hlt) next := hch i (by omega)
        have hpn_ne : prev ≠ next := fun e => by
          have := (List.Nodup.getElem_inj_iff hnd).mp e; omega
        have hpair_sub : ({prev, next} : Finset (Fin m)) ⊆ univ.filter (adjD ((arm r)[i]'hlt)) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hprev_adj⟩
          · exact mem_filter.mpr ⟨mem_univ _, hnext_adj⟩
        have hpair_eq : ({prev, next} : Finset (Fin m)) = univ.filter (adjD ((arm r)[i]'hlt)) :=
          Finset.eq_of_subset_of_card_le hpair_sub (by rw [card_pair hpn_ne]; exact hdeg2)
        have hy_in : y ∈ ({prev, next} : Finset (Fin m)) := hpair_eq ▸ mem_filter.mpr ⟨mem_univ _, hy⟩
        simp only [mem_insert, mem_singleton] at hy_in
        rcases hy_in with rfl | rfl <;> exact List.getElem_mem _
    let Uall : Finset (Fin m) := (arm 0).toFinset ∪ (arm 1).toFinset ∪ (arm 2).toFinset
    have hUall_univ : Uall = univ := by
      refine hclosed_univ Uall ⟨c, mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr ((harm_all 0).2.2.1 ▸ List.getElem_mem _)))⟩ ?_
      intro a ha y hay
      by_cases hac : a = c
      · subst hac
        have hyNc : y ∈ Nc := mem_filter.mpr ⟨mem_univ _, hay⟩
        let r := eN.symm ⟨y, hyNc⟩
        have hyr : y = nbr r := by simp [nbr, r]
        have hr_val : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by omega
        rcases hr_val with hr0 | hr1 | hr2
        · have hr : r = 0 := Fin.ext hr0
          rw [hr] at hyr
          have hmem : y ∈ (arm 0).toFinset := by
            rw [hyr, ← (harm_all 0).2.2.2.1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          exact mem_union_left _ (mem_union_left _ hmem)
        · have hr : r = 1 := Fin.ext hr1
          rw [hr] at hyr
          have hmem : y ∈ (arm 1).toFinset := by
            rw [hyr, ← (harm_all 1).2.2.2.1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          exact mem_union_left _ (mem_union_right _ hmem)
        · have hr : r = 2 := Fin.ext hr2
          rw [hr] at hyr
          have hmem : y ∈ (arm 2).toFinset := by
            rw [hyr, ← (harm_all 2).2.2.2.1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          exact mem_union_right _ hmem
      · have hcase : ∀ r : Fin 3, a ∈ (arm r).toFinset → y ∈ (arm r).toFinset := by
          intro r har
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp har)
          have hi1 : 1 ≤ i := by
            by_contra h0; have : i = 0 := by omega
            subst this; exact hac (harm_all r).2.2.1
          exact List.mem_toFinset.mpr (harm_closed r i hi1 hi y hay)
        rcases mem_union.mp ha with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · exact mem_union_left _ (mem_union_left _ (hcase 0 h0))
          · exact mem_union_left _ (mem_union_right _ (hcase 1 h1))
        · exact mem_union_right _ (hcase 2 h2)
    have harm_disj : ∀ r1 r2 : Fin 3, r1 ≠ r2 →
        ∀ i (hi1 : 1 ≤ i) (hi : i < (arm r1).length),
        ∀ j (hj1 : 1 ≤ j) (hj : j < (arm r2).length),
          (arm r1)[i]'hi ≠ (arm r2)[j]'hj := by
      intro r1 r2 hr12 i hi1 hi j hj1 hj heq
      let bad : ℕ → Prop := fun idx => ∃ (h1 : 1 ≤ idx) (hlt : idx < (arm r1).length),
        ∃ j, ∃ (_ : 1 ≤ j), ∃ (hjlt : j < (arm r2).length), (arm r1)[idx]'hlt = (arm r2)[j]'hjlt
      have hex_bad : ∃ idx, bad idx := ⟨i, hi1, hi, j, hj1, hj, heq⟩
      set i0 := Nat.find hex_bad
      obtain ⟨hi0_1, hi0_lt, j0, hj0_1, hj0_lt, hij_eq⟩ := Nat.find_spec hex_bad
      have hi0_min : ∀ i' < i0, ¬ bad i' := fun i' hi' => Nat.find_min hex_bad hi'
      have hk3 : 3 ≤ i0 + j0 := by
        by_contra hlt3
        have h11 : i0 = 1 ∧ j0 = 1 := by omega
        have h1 : (arm r1)[1]'(by have := harm_len r1; omega) = (arm r2)[1]'(by have := harm_len r2; omega) := by
          calc (arm r1)[1]'(by have := harm_len r1; omega) = (arm r1)[i0]'hi0_lt := by congr 1; exact h11.1.symm
            _ = (arm r2)[j0]'hj0_lt := hij_eq
            _ = (arm r2)[1]'(by have := harm_len r2; omega) := by congr 1; exact h11.2
        rw [(harm_all r1).2.2.2.1, (harm_all r2).2.2.2.1] at h1
        exact hr12 (hnbr_inj h1)
      let k := i0 + j0
      let cyc : Fin k → Fin m := fun s =>
        if h : s.val ≤ i0 then (arm r1)[s.val]'(by omega)
        else (arm r2)[i0 + j0 - s.val]'(by omega)
      have hcyc_inj : Function.Injective cyc := by
        intro s1 s2 hs
        dsimp [cyc] at hs
        split_ifs at hs with h1 h2 h2
        · have := (List.Nodup.getElem_inj_iff (harm_all r1).2.1).mp hs; ext; exact this
        · by_cases hs10 : s1.val = 0
          · have h1c : (arm r1)[s1.val]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) :=
              (show (arm r1)[s1.val]'(by omega) = (arm r1)[0]'(by have := harm_len r1; omega) by congr 1).trans
                ((harm_all r1).2.2.1.trans (harm_all r2).2.2.1.symm)
            rw [h1c] at hs
            have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; omega
          · by_cases hs1i0 : s1.val = i0
            · have : (arm r1)[s1.val]'(by omega) = (arm r2)[j0]'hj0_lt := by
                trans (arm r1)[i0]'hi0_lt
                · congr 1
                · exact hij_eq
              rw [this] at hs
              have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; omega
            · exfalso
              exact hi0_min s1.val (by omega) ⟨by omega, by omega, i0 + j0 - s2.val, by omega, by omega, hs⟩
        · by_cases hs20 : s2.val = 0
          · have h2c : (arm r1)[s2.val]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) :=
              (show (arm r1)[s2.val]'(by omega) = (arm r1)[0]'(by have := harm_len r1; omega) by congr 1).trans
                ((harm_all r1).2.2.1.trans (harm_all r2).2.2.1.symm)
            rw [h2c] at hs
            have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; omega
          · by_cases hs2i0 : s2.val = i0
            · have : (arm r1)[s2.val]'(by omega) = (arm r2)[j0]'hj0_lt := by
                trans (arm r1)[i0]'hi0_lt
                · congr 1
                · exact hij_eq
              rw [this] at hs
              have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; omega
            · exfalso
              exact hi0_min s2.val (by omega) ⟨by omega, by omega, i0 + j0 - s1.val, by omega, by omega, hs.symm⟩
        · have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hs; ext; omega
      refine Order12.Deficit19Roots.no_cycle_dynkin α hli hnorm hobtuse hk3 cyc hcyc_inj ?_
      intro s
      have hs_lt : s.val < i0 + j0 := s.isLt
      by_cases hs1 : s.val < i0
      · have hmod : (s.val + 1) % k = s.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hcur : cyc s = (arm r1)[s.val]'(by omega) := dif_pos (by omega)
        have hnxt : cyc ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = (arm r1)[s.val + 1]'(by omega) := by
          dsimp [cyc]; rw [dif_pos (by omega)]; congr 1
        rw [hcur, hnxt]; exact ((harm_all r1).2.2.2.2.1 s.val (by omega)).2
      · by_cases hs2 : s.val = i0
        · have hcur : cyc s = (arm r2)[j0]'hj0_lt := by
            dsimp [cyc]; rw [dif_pos (by omega)]
            trans (arm r1)[i0]'hi0_lt
            · congr 1
            · exact hij_eq
          have hnxt : cyc ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = (arm r2)[j0 - 1]'(by omega) := by
            by_cases hj1 : j0 = 1
            · have hmod : (s.val + 1) % k = 0 := by rw [show s.val + 1 = k by omega, Nat.mod_self]
              dsimp [cyc]; rw [dif_pos (by omega)]
              calc (arm r1)[(s.val + 1) % k]'(by omega) = (arm r1)[0]'(by have := harm_len r1; omega) := by congr 1
                _ = c := (harm_all r1).2.2.1
                _ = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
                _ = (arm r2)[j0 - 1]'(by omega) := by congr 1; omega
            · have hmod : (s.val + 1) % k = i0 + 1 := by rw [hs2]; exact Nat.mod_eq_of_lt (by omega)
              dsimp [cyc]; rw [dif_neg (by omega)]; congr 1; omega
          rw [hcur, hnxt, dot_comm]
          have h := ((harm_all r2).2.2.2.2.1 (j0 - 1) (by omega)).2
          have heq' : (arm r2)[j0 - 1 + 1]'(by omega) = (arm r2)[j0]'hj0_lt := by congr 1; omega
          rw [heq'] at h; exact h
        · by_cases hs3 : s.val + 1 < k
          · have hmod : (s.val + 1) % k = s.val + 1 := Nat.mod_eq_of_lt hs3
            have hcur : cyc s = (arm r2)[i0 + j0 - s.val]'(by omega) := dif_neg (by omega)
            have hnxt : cyc ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = (arm r2)[i0 + j0 - (s.val + 1)]'(by omega) := by
              dsimp [cyc]; rw [dif_neg (by omega)]; congr 1; omega
            rw [hcur, hnxt, dot_comm]
            have h := ((harm_all r2).2.2.2.2.1 (i0 + j0 - (s.val + 1)) (by omega)).2
            have heq' : (arm r2)[i0 + j0 - (s.val + 1) + 1]'(by omega) = (arm r2)[i0 + j0 - s.val]'(by omega) := by
              congr 1; omega
            rw [heq'] at h; exact h
          · have hmod : (s.val + 1) % k = 0 := by rw [show s.val + 1 = k by omega, Nat.mod_self]
            have hcur : cyc s = (arm r2)[1]'(by have := harm_len r2; omega) := by
              dsimp [cyc]; rw [dif_neg (by omega)]; congr 1; omega
            have hnxt : cyc ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = (arm r2)[0]'(by have := harm_len r2; omega) := by
              dsimp [cyc]; rw [dif_pos (by omega)]
              calc (arm r1)[(s.val + 1) % k]'(by omega) = (arm r1)[0]'(by have := harm_len r1; omega) := by congr 1
                _ = c := (harm_all r1).2.2.1
                _ = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
            rw [hcur, hnxt, dot_comm]
            exact ((harm_all r2).2.2.2.2.1 0 (by have := harm_len r2; omega)).2
    let L : Fin 3 → ℕ := fun r => (arm r).length - 1
    have hL_pos : ∀ r : Fin 3, 1 ≤ L r := fun r => by have := harm_len r; dsimp [L]; omega
    have hsum_L : 1 + L 0 + L 1 + L 2 = m := by
      let T : Fin 3 → Finset (Fin m) := fun r => (arm r).toFinset.erase c
      have hT_card : ∀ r : Fin 3, (T r).card = L r := fun r => by
        dsimp [T, L]
        rw [card_erase_of_mem (List.mem_toFinset.mpr ((harm_all r).2.2.1 ▸ List.getElem_mem _)),
          List.toFinset_card_of_nodup (harm_all r).2.1]
      have hT_disj : ∀ r1 r2 : Fin 3, r1 ≠ r2 → Disjoint (T r1) (T r2) := fun r1 r2 hr =>
        Finset.disjoint_left.mpr fun x hx1 hx2 => by
          have ⟨hxc, hx1'⟩ := mem_erase.mp hx1
          have ⟨_, hx2'⟩ := mem_erase.mp hx2
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx1')
          obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx2')
          have hi1 : 1 ≤ i := by
            by_contra h0; have hi0 : i = 0 := by omega
            subst hi0; exact hxc (harm_all r1).2.2.1
          have hj1 : 1 ≤ j := by
            by_contra h0; have hj0 : j = 0 := by omega
            subst hj0; exact hxc (heq.symm.trans (harm_all r2).2.2.1)
          exact harm_disj r1 r2 hr i hi1 hi j hj1 hj heq.symm
      have hU_eq : Uall = insert c (T 0 ∪ T 1 ∪ T 2) := by
        ext x; simp only [Uall, T, mem_union, mem_insert, mem_erase]
        by_cases hxc : x = c
        · rw [hxc]
          have hc0 : c ∈ (arm 0).toFinset := List.mem_toFinset.mpr ((harm_all 0).2.2.1 ▸ List.getElem_mem _)
          simp [hc0]
        · simp [hxc]
      have hc_not : c ∉ T 0 ∪ T 1 ∪ T 2 := by simp [T]
      have hcard := congrArg Finset.card (hU_eq.symm.trans hUall_univ)
      rw [card_insert_of_notMem hc_not, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT_disj 0 2 (by decide), hT_disj 1 2 (by decide)⟩),
        card_union_of_disjoint (hT_disj 0 1 (by decide)), hT_card 0, hT_card 1, hT_card 2, card_univ, Fintype.card_fin] at hcard
      omega
    have hsort : ∃ r0 r1 r2 : Fin 3, r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 ∧ L r0 ≤ L r1 ∧ L r1 ≤ L r2 := by
      by_cases h01 : L 0 ≤ L 1
      · by_cases h12 : L 1 ≤ L 2
        · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
        · by_cases h02 : L 0 ≤ L 2
          · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, by omega⟩
          · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h01⟩
      · by_cases h02 : L 0 ≤ L 2
        · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, h02⟩
        · by_cases h12 : L 1 ≤ L 2
          · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, by omega⟩
          · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩
    obtain ⟨r0, r1, r2, hr01, hr02, hr12, hL01, hL12⟩ := hsort
    have hlen_r : ∀ r : Fin 3, (arm r).length = L r + 1 := fun r => by have := harm_len r; dsimp [L]; omega
    have hlen_r0 : (arm r0).length = L r0 + 1 := hlen_r r0
    have hlen_r1 : (arm r1).length = L r1 + 1 := hlen_r r1
    have hlen_r2 : (arm r2).length = L r2 + 1 := hlen_r r2
    have hsum_L' : 1 + L r0 + L r1 + L r2 = m := by
      have hcases : (r0 = 0 ∧ r1 = 1 ∧ r2 = 2) ∨ (r0 = 0 ∧ r1 = 2 ∧ r2 = 1) ∨
          (r0 = 1 ∧ r1 = 0 ∧ r2 = 2) ∨ (r0 = 1 ∧ r1 = 2 ∧ r2 = 0) ∨
          (r0 = 2 ∧ r1 = 0 ∧ r2 = 1) ∨ (r0 = 2 ∧ r1 = 1 ∧ r2 = 0) := by
        fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;> simp at hr01 hr02 hr12 ⊢
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    -- Fast generic tripod injectivity helper (avoids O(t^2) fin_cases!):
    have htripod_inj : ∀ {t : ℕ} (tag : Fin t → Option (Fin 3 × ℕ))
        (htag_inj : Function.Injective tag)
        (htag_ok : ∀ i, match tag i with | none => True | some (r, k) => 1 ≤ k ∧ k < (arm r).length),
        Function.Injective (fun i : Fin t =>
          match h : tag i with
          | none => c
          | some (r, k) => (arm r)[k]'(by have := htag_ok i; rw [h] at this; exact this.2)) := by
      intro t tag htag_inj htag_ok i j hij
      apply htag_inj
      dsimp only at hij
      split at hij
      · rename_i hti
        split at hij
        · rename_i htj; rw [hti, htj]
        · rename_i r k htj
          have hok := htag_ok j; rw [htj] at hok
          have heq : (arm r)[k]'hok.2 = (arm r)[0]'(by have := harm_len r; omega) := hij.symm.trans (harm_all r).2.2.1.symm
          have := (List.Nodup.getElem_inj_iff (harm_all r).2.1).mp heq; omega
      · rename_i r1 k1 hti
        have hok1 := htag_ok i; rw [hti] at hok1
        split at hij
        · rename_i htj
          have heq : (arm r1)[k1]'hok1.2 = (arm r1)[0]'(by have := harm_len r1; omega) := hij.trans (harm_all r1).2.2.1.symm
          have := (List.Nodup.getElem_inj_iff (harm_all r1).2.1).mp heq; omega
        · rename_i r2 k2 htj
          have hok2 := htag_ok j; rw [htj] at hok2
          by_cases hr : r1 = r2
          · subst hr
            have hk : k1 = k2 := (List.Nodup.getElem_inj_iff (harm_all r1).2.1).mp hij
            rw [hti, htj, hk]
          · exact False.elim (harm_disj r1 r2 hr k1 hok1.1 hok1.2 k2 hok2.1 hok2.2 hij)
    -- Exclude Ẽ_6: ¬ (2 ≤ L r0)
    have hL0_eq1 : L r0 = 1 := by
      by_contra hne1
      have h20 : 2 ≤ L r0 := by have := hL_pos r0; omega
      have h21 : 2 ≤ L r1 := by omega
      have h22 : 2 ≤ L r2 := by omega
      let tag : Fin 7 → Option (Fin 3 × ℕ) :=
        ![none, some (r0, 1), some (r0, 2), some (r1, 1), some (r1, 2), some (r2, 1), some (r2, 2)]
      have htag_inj : Function.Injective tag := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [tag] at hij ⊢ <;>
          first | exact hr01 hij | exact hr02 hij | exact hr12 hij |
                  exact hr01.symm hij | exact hr02.symm hij | exact hr12.symm hij
      have htag_ok : ∀ i : Fin 7, match tag i with | none => True | some (r, k) => 1 ≤ k ∧ k < (arm r).length := by
        intro i; fin_cases i <;> dsimp [tag] <;> omega
      let v : Fin 7 → Fin m := fun i =>
        match h : tag i with
        | none => c
        | some (r, k) => (arm r)[k]'(by have := htag_ok i; rw [h] at this; exact this.2)
      have hv_inj : Function.Injective v := htripod_inj tag htag_inj htag_ok
      let w : Fin 7 → ℝ := ![3, 2, 1, 2, 1, 2, 1]
      let edges : List (Fin 7 × Fin 7) := [(0,1), (1,2), (0,3), (3,4), (0,5), (5,6)]
      refine contra_of_indexed_tree α hli hnorm hobtuse v hv_inj w
        (fun i => by fin_cases i <;> simp [w]) ⟨0, by simp [w]⟩ edges
        (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by decide) ?_ (by simp [edges, w, Fin.sum_univ_succ]; norm_num)
      intro p hp
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : v 0 = (arm r0)[0]'(by have := harm_len r0; omega) := (harm_all r0).2.2.1.symm
        rw [h0]; exact ((harm_all r0).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r0).2.2.2.2.1 1 (by omega)).2
      · have h0 : v 0 = (arm r1)[0]'(by have := harm_len r1; omega) := (harm_all r1).2.2.1.symm
        rw [h0]; exact ((harm_all r1).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r1).2.2.2.2.1 1 (by omega)).2
      · have h0 : v 0 = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
        rw [h0]; exact ((harm_all r2).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 1 (by omega)).2
    -- Exclude Ẽ_7: ¬ (3 ≤ L r1)
    have hL1_le2 : L r1 ≤ 2 := by
      by_contra hgt2
      have h31 : 3 ≤ L r1 := by omega
      have h32 : 3 ≤ L r2 := by omega
      have h10 : 1 ≤ L r0 := hL_pos r0
      let tag : Fin 8 → Option (Fin 3 × ℕ) :=
        ![none, some (r0, 1), some (r1, 1), some (r1, 2), some (r1, 3), some (r2, 1), some (r2, 2), some (r2, 3)]
      have htag_inj : Function.Injective tag := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [tag] at hij ⊢ <;>
          first | exact hr01 hij | exact hr02 hij | exact hr12 hij |
                  exact hr01.symm hij | exact hr02.symm hij | exact hr12.symm hij
      have htag_ok : ∀ i : Fin 8, match tag i with | none => True | some (r, k) => 1 ≤ k ∧ k < (arm r).length := by
        intro i; fin_cases i <;> dsimp [tag] <;> omega
      let v : Fin 8 → Fin m := fun i =>
        match h : tag i with
        | none => c
        | some (r, k) => (arm r)[k]'(by have := htag_ok i; rw [h] at this; exact this.2)
      have hv_inj : Function.Injective v := htripod_inj tag htag_inj htag_ok
      let w : Fin 8 → ℝ := ![4, 2, 3, 2, 1, 3, 2, 1]
      let edges : List (Fin 8 × Fin 8) := [(0,1), (0,2), (2,3), (3,4), (0,5), (5,6), (6,7)]
      refine contra_of_indexed_tree α hli hnorm hobtuse v hv_inj w
        (fun i => by fin_cases i <;> simp [w]) ⟨0, by simp [w]⟩ edges
        (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by decide) ?_ (by simp [edges, w, Fin.sum_univ_succ]; norm_num)
      intro p hp
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : v 0 = (arm r0)[0]'(by have := harm_len r0; omega) := (harm_all r0).2.2.1.symm
        rw [h0]; exact ((harm_all r0).2.2.2.2.1 0 (by omega)).2
      · have h0 : v 0 = (arm r1)[0]'(by have := harm_len r1; omega) := (harm_all r1).2.2.1.symm
        rw [h0]; exact ((harm_all r1).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r1).2.2.2.2.1 1 (by omega)).2
      · exact ((harm_all r1).2.2.2.2.1 2 (by omega)).2
      · have h0 : v 0 = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
        rw [h0]; exact ((harm_all r2).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 1 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 2 (by omega)).2
    -- Exclude Ẽ_8: ¬ (L r1 = 2) (since m ≥ 12 forces L r2 ≥ 8 ≥ 5!)
    have hL1_eq1 : L r1 = 1 := by
      by_contra hne1
      have h21 : L r1 = 2 := by have := hL_pos r1; omega
      have h52 : 5 ≤ L r2 := by omega
      have h10 : 1 ≤ L r0 := hL_pos r0
      let tag : Fin 9 → Option (Fin 3 × ℕ) :=
        ![none, some (r0, 1), some (r1, 1), some (r1, 2), some (r2, 1), some (r2, 2), some (r2, 3), some (r2, 4), some (r2, 5)]
      have htag_inj : Function.Injective tag := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [tag] at hij ⊢ <;>
          first | exact hr01 hij | exact hr02 hij | exact hr12 hij |
                  exact hr01.symm hij | exact hr02.symm hij | exact hr12.symm hij
      have htag_ok : ∀ i : Fin 9, match tag i with | none => True | some (r, k) => 1 ≤ k ∧ k < (arm r).length := by
        intro i; fin_cases i <;> dsimp [tag] <;> omega
      let v : Fin 9 → Fin m := fun i =>
        match h : tag i with
        | none => c
        | some (r, k) => (arm r)[k]'(by have := htag_ok i; rw [h] at this; exact this.2)
      have hv_inj : Function.Injective v := htripod_inj tag htag_inj htag_ok
      let w : Fin 9 → ℝ := ![6, 3, 4, 2, 5, 4, 3, 2, 1]
      let edges : List (Fin 9 × Fin 9) := [(0,1), (0,2), (2,3), (0,4), (4,5), (5,6), (6,7), (7,8)]
      refine contra_of_indexed_tree α hli hnorm hobtuse v hv_inj w
        (fun i => by fin_cases i <;> simp [w]) ⟨0, by simp [w]⟩ edges
        (by intro p hp; simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by decide) ?_ (by simp [edges, w, Fin.sum_univ_succ]; norm_num)
      intro p hp
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h0 : v 0 = (arm r0)[0]'(by have := harm_len r0; omega) := (harm_all r0).2.2.1.symm
        rw [h0]; exact ((harm_all r0).2.2.2.2.1 0 (by omega)).2
      · have h0 : v 0 = (arm r1)[0]'(by have := harm_len r1; omega) := (harm_all r1).2.2.1.symm
        rw [h0]; exact ((harm_all r1).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r1).2.2.2.2.1 1 (by omega)).2
      · have h0 : v 0 = (arm r2)[0]'(by have := harm_len r2; omega) := (harm_all r2).2.2.1.symm
        rw [h0]; exact ((harm_all r2).2.2.2.2.1 0 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 1 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 2 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 3 (by omega)).2
      · exact ((harm_all r2).2.2.2.2.1 4 (by omega)).2
    -- Now L r0 = 1, L r1 = 1, L r2 = m - 3: explicit D_m embedding!
    have hL2_eq : (arm r2).length = m - 2 := by omega
    -- Bijection label : Fin m ≃ Fin m mapping:
    -- 0 ↦ nbr r0 (leaf 1), 1 ↦ nbr r1 (leaf 2), 2 ↦ c (center), k (3 ≤ k < m) ↦ (arm r2)[k - 2]!
    let lbl : Fin m → Fin m := fun idx =>
      if idx.val = 0 then nbr r0
      else if idx.val = 1 then nbr r1
      else (arm r2)[idx.val - 2]'(by omega)
    have hlbl_inj : Function.Injective lbl := by
      intro i j hij
      have hne_c : ∀ (r : Fin 3) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < (arm r).length), (arm r)[k]'hk ≠ c := by
        intro r k hk1 hk e; rw [← (harm_all r).2.2.1] at e
        have := (List.Nodup.getElem_inj_iff (harm_all r).2.1).mp e; omega
      have h0_eq : nbr r0 = (arm r0)[1]'(by omega) := (harm_all r0).2.2.2.1.symm
      have h1_eq : nbr r1 = (arm r1)[1]'(by omega) := (harm_all r1).2.2.2.1.symm
      dsimp [lbl] at hij
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · ext; omega
      · rw [if_pos hi0, if_neg hj0] at hij
        by_cases hj1 : j.val = 1
        · rw [if_pos hj1] at hij; exact absurd (hnbr_inj hij) hr01
        · rw [if_neg hj1] at hij
          by_cases hj2 : j.val = 2
          · have : (arm r2)[j.val - 2]'(by omega) = c :=
              (show (arm r2)[j.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) by congr 1; omega).trans
                (harm_all r2).2.2.1
            rw [this, h0_eq] at hij; exact absurd hij (hne_c r0 1 (by omega) _)
          · rw [h0_eq] at hij; exact absurd hij (harm_disj r0 r2 hr02 1 (by omega) _ (j.val - 2) (by omega) _)
      · rw [if_neg hi0, if_pos hj0] at hij
        by_cases hi1 : i.val = 1
        · rw [if_pos hi1] at hij; exact absurd (hnbr_inj hij) hr01.symm
        · rw [if_neg hi1] at hij
          by_cases hi2 : i.val = 2
          · have : (arm r2)[i.val - 2]'(by omega) = c :=
              (show (arm r2)[i.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) by congr 1; omega).trans
                (harm_all r2).2.2.1
            rw [this, h0_eq] at hij; exact absurd hij.symm (hne_c r0 1 (by omega) _)
          · rw [h0_eq] at hij; exact absurd hij.symm (harm_disj r0 r2 hr02 1 (by omega) _ (i.val - 2) (by omega) _)
      · rw [if_neg hi0, if_neg hj0] at hij
        by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
        · ext; omega
        · rw [if_pos hi1, if_neg hj1] at hij
          by_cases hj2 : j.val = 2
          · have : (arm r2)[j.val - 2]'(by omega) = c :=
              (show (arm r2)[j.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) by congr 1; omega).trans
                (harm_all r2).2.2.1
            rw [this, h1_eq] at hij; exact absurd hij (hne_c r1 1 (by omega) _)
          · rw [h1_eq] at hij; exact absurd hij (harm_disj r1 r2 hr12 1 (by omega) _ (j.val - 2) (by omega) _)
        · rw [if_neg hi1, if_pos hj1] at hij
          by_cases hi2 : i.val = 2
          · have : (arm r2)[i.val - 2]'(by omega) = c :=
              (show (arm r2)[i.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) by congr 1; omega).trans
                (harm_all r2).2.2.1
            rw [this, h1_eq] at hij; exact absurd hij.symm (hne_c r1 1 (by omega) _)
          · rw [h1_eq] at hij; exact absurd hij.symm (harm_disj r1 r2 hr12 1 (by omega) _ (i.val - 2) (by omega) _)
        · rw [if_neg hi1, if_neg hj1] at hij
          have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hij; ext; omega
    let eL : Fin m ≃ Fin m := Equiv.ofBijective lbl (Finite.injective_iff_bijective.mp hlbl_inj)
    -- Standard D_m vectors on Fin (m + 1):
    -- idx 0 -> e_0 + e_1; idx 1 -> e_1 - e_0; idx k (k ≥ 2) -> e_k - e_{k-1}
    let stdD : Fin m → Fin (m + 1) → ℤ := fun idx k =>
      if idx.val = 0 then (if k.val = 0 then 1 else 0) + (if k.val = 1 then 1 else 0)
      else if idx.val = 1 then (if k.val = 1 then 1 else 0) - (if k.val = 0 then 1 else 0)
      else (if k.val = idx.val then 1 else 0) - (if k.val = idx.val - 1 then 1 else 0)
    refine ⟨fun v => stdD (eL.symm v), fun v1 v2 => ?_⟩
    set i := eL.symm v1; set j := eL.symm v2
    have hv1 : v1 = lbl i := (eL.apply_symm_apply v1).symm
    have hv2 : v2 = lbl j := (eL.apply_symm_apply v2).symm
    rw [hv1, hv2]
    -- Compute dot of stdD i and stdD j explicitly!
    have hstd_dot : ∑ k : Fin (m + 1), (stdD i k : ℝ) * (stdD j k : ℝ) =
        if i = j then 2
        else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
                (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
                (2 ≤ i.val ∧ 2 ≤ j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) then -1 else 0 := by
      have hkd : ∀ a b : ℕ, a < m + 1 → b < m + 1 →
          ∑ k : Fin (m + 1), (if k.val = a then (1 : ℝ) else 0) * (if k.val = b then (1 : ℝ) else 0) =
            if a = b then 1 else 0 := by
        intro a b ha hb
        have h1 : ∀ k : Fin (m + 1), (if k.val = a then (1 : ℝ) else 0) * (if k.val = b then (1 : ℝ) else 0) =
            if k = ⟨a, ha⟩ then (if a = b then 1 else 0) else 0 := by
          intro k; by_cases hka : k.val = a
          · have hke : k = ⟨a, ha⟩ := Fin.ext hka
            subst hke; by_cases hab : a = b <;> simp [hab]
          · have hke : k ≠ ⟨a, ha⟩ := fun e => hka (congrArg Fin.val e)
            simp [hka, hke]
        simp_rw [h1]; simp
      dsimp [stdD]
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        simp only [hi0, hj0, ↓reduceIte, hij, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
        simp_rw [add_mul, mul_add, sum_add_distrib]
        rw [hkd 0 0 (by omega) (by omega), hkd 0 1 (by omega) (by omega),
            hkd 1 0 (by omega) (by omega), hkd 1 1 (by omega) (by omega)]; norm_num
      · simp only [hi0, hj0, ↓reduceIte]
        by_cases hj1 : j.val = 1
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hj1, ↓reduceIte, hij, hi0, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
          rw [hkd 0 1 (by omega) (by omega), hkd 0 0 (by omega) (by omega),
              hkd 1 1 (by omega) (by omega), hkd 1 0 (by omega) (by omega)]; norm_num
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hj1, ↓reduceIte, hij, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
          rw [hkd 0 j.val (by omega) (by omega), hkd 0 (j.val - 1) (by omega) (by omega),
              hkd 1 j.val (by omega) (by omega), hkd 1 (j.val - 1) (by omega) (by omega)]
          by_cases hj2 : j.val = 2
          · simp [hi0, hj0, hj1, hj2]
          · have hjm1 : j.val - 1 ≠ 1 := by omega
            have hjm0 : j.val - 1 ≠ 0 := by omega
            simp [hi0, hj0, hj1, hj2, hjm1, hjm0, Ne.symm]
      · simp only [hi0, hj0, ↓reduceIte]
        by_cases hi1 : i.val = 1
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hi1, ↓reduceIte, hij, hj0, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_add, sum_sub_distrib, sum_add_distrib]
          rw [hkd 1 0 (by omega) (by omega), hkd 1 1 (by omega) (by omega),
              hkd 0 0 (by omega) (by omega), hkd 0 1 (by omega) (by omega)]; norm_num
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hi1, ↓reduceIte, hij, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_add, sum_sub_distrib, sum_add_distrib]
          rw [hkd i.val 0 (by omega) (by omega), hkd i.val 1 (by omega) (by omega),
              hkd (i.val - 1) 0 (by omega) (by omega), hkd (i.val - 1) 1 (by omega) (by omega)]
          by_cases hi2 : i.val = 2
          · simp [hi0, hi1, hj0, hi2]
          · have him1 : i.val - 1 ≠ 1 := by omega
            have him0 : i.val - 1 ≠ 0 := by omega
            simp [hi0, hi1, hj0, hi2, him1, him0]
      · simp only [hi0, hj0, ↓reduceIte]
        by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
        · have hij : i = j := Fin.ext (by omega)
          simp only [hi1, hj1, ↓reduceIte, hij, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_sub, sum_sub_distrib]
          rw [hkd 1 1 (by omega) (by omega), hkd 1 0 (by omega) (by omega),
              hkd 0 1 (by omega) (by omega), hkd 0 0 (by omega) (by omega)]; norm_num
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hi1, hj1, ↓reduceIte, hij, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_sub, sum_sub_distrib]
          rw [hkd 1 j.val (by omega) (by omega), hkd 1 (j.val - 1) (by omega) (by omega),
              hkd 0 j.val (by omega) (by omega), hkd 0 (j.val - 1) (by omega) (by omega)]
          by_cases hj2 : j.val = 2
          · simp [hi0, hi1, hj0, hj1, hj2]
          · have hjm1 : j.val - 1 ≠ 1 := by omega
            have hjm0 : j.val - 1 ≠ 0 := by omega
            simp [hi0, hi1, hj0, hj1, hj2, hjm1, hjm0, Ne.symm]
        · have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
          simp only [hi1, hj1, ↓reduceIte, hij, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_sub, sum_sub_distrib]
          rw [hkd i.val 1 (by omega) (by omega), hkd i.val 0 (by omega) (by omega),
              hkd (i.val - 1) 1 (by omega) (by omega), hkd (i.val - 1) 0 (by omega) (by omega)]
          by_cases hi2 : i.val = 2
          · simp [hi0, hi1, hj0, hj1, hi2]
          · have him1 : i.val - 1 ≠ 1 := by omega
            have him0 : i.val - 1 ≠ 0 := by omega
            simp [hi0, hi1, hj0, hj1, hi2, him1, him0]
        · simp only [hi1, hj1, ↓reduceIte, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
          simp_rw [sub_mul, mul_sub, sum_sub_distrib]
          rw [hkd i.val j.val (by omega) (by omega), hkd i.val (j.val - 1) (by omega) (by omega),
              hkd (i.val - 1) j.val (by omega) (by omega), hkd (i.val - 1) (j.val - 1) (by omega) (by omega)]
          by_cases hij : i = j
          · rw [hij]; simp [show j.val ≠ j.val - 1 by omega, show j.val - 1 ≠ j.val by omega]; norm_num
          · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
            have hne' : i.val - 1 ≠ j.val - 1 := by omega
            by_cases h1 : i.val + 1 = j.val
            · have h1a : i.val = j.val - 1 := by omega
              have h1b : i.val - 1 ≠ j.val := by omega
              rw [if_neg hne, if_pos h1a, if_neg h1b, if_neg hne']
              simp [hij, h1, hi0, hi1, hj0, hj1, show 2 ≤ i.val by omega, show 2 ≤ j.val by omega]
            · by_cases h2 : j.val + 1 = i.val
              · have h2a : i.val - 1 = j.val := by omega
                have h2b : i.val ≠ j.val - 1 := by omega
                rw [if_neg hne, if_neg h2b, if_pos h2a, if_neg hne']
                simp [hij, h1, h2, hi0, hi1, hj0, hj1, show 2 ≤ i.val by omega, show 2 ≤ j.val by omega]
              · have h3a : i.val ≠ j.val - 1 := by omega
                have h3b : i.val - 1 ≠ j.val := by omega
                simp [hij, hne, hne', h1, h2, h3a, h3b, hi0, hi1, hj0, hj1]
    dsimp only; rw [show eL.symm (lbl i) = i from eL.symm_apply_apply i,
      show eL.symm (lbl j) = j from eL.symm_apply_apply j, hstd_dot]
    by_cases hij : i = j
    · rw [hij]; simp [hnorm]
    · simp only [hij, ↓reduceIte]
      have hlbl_ne : lbl i ≠ lbl j := fun e => hij (hlbl_inj e)
      -- Every edge of D_m is an actual edge of adjD; conversely, by acyclicity / arm closure, no other pair is adjacent!
      -- Wait: if (i, j) is NOT a D_m edge, could adjD (lbl i) (lbl j) hold?
      -- NO! Because:
      -- - lbl 0 = nbr r0 has L r0 = 1, so its ONLY neighbor in arm r0 is c = lbl 2, and by harm_closed all its neighbors are in arm r0 = {c, nbr r0}!
      -- - lbl 1 = nbr r1 has L r1 = 1, so its ONLY neighbor is c = lbl 2!
      -- - lbl 2 = c has degree 3, and its 3 neighbors are nbr r0 = lbl 0, nbr r1 = lbl 1, nbr r2 = lbl 3!
      -- - lbl k (k ≥ 3) is (arm r2)[k - 2] with deg ≤ 2, whose ONLY neighbors are (arm r2)[k-3] = lbl (k-1) and (if k+1 < m) (arm r2)[k-1] = lbl (k+1)!
      have hdot_iff : adjD (lbl i) (lbl j) ↔
          (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
          (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
          (2 ≤ i.val ∧ 2 ≤ j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
        constructor
        · intro hadj_ij
          by_cases hi0 : i.val = 0
          · have hli0 : lbl i = (arm r0)[1]'(by omega) := by simp [lbl, hi0, (harm_all r0).2.2.2.1]
            rw [hli0] at hadj_ij
            have hj_mem := harm_closed r0 1 (by omega) (by omega) (lbl j) hadj_ij
            have hj_eq := last_nbr_is_pred α hli hnorm hobtuse (arm r0) (harm_all r0).1 (harm_all r0).2.1
              (harm_all r0).2.2.2.2.1 (lbl j) hj_mem (by
                have : (arm r0)[(arm r0).length - 1]'(by omega) = (arm r0)[1]'(by omega) := by congr 1
                rw [this]; exact hadj_ij)
            have hjc : lbl j = c :=
              hj_eq.trans ((show (arm r0)[(arm r0).length - 2]'(by omega) = (arm r0)[0]'(by omega) by congr 1; omega).trans (harm_all r0).2.2.1)
            have hj2 : j.val = 2 := by
              have hc_lbl : lbl ⟨2, by omega⟩ = c := by simp [lbl, (harm_all r2).2.2.1]
              have := hlbl_inj (hjc.trans hc_lbl.symm); exact congrArg Fin.val this
            exact Or.inl ⟨hi0, hj2⟩
          · by_cases hi1 : i.val = 1
            · have hli1 : lbl i = (arm r1)[1]'(by omega) := by simp [lbl, hi1, (harm_all r1).2.2.2.1]
              rw [hli1] at hadj_ij
              have hj_mem := harm_closed r1 1 (by omega) (by omega) (lbl j) hadj_ij
              have hj_eq := last_nbr_is_pred α hli hnorm hobtuse (arm r1) (harm_all r1).1 (harm_all r1).2.1
                (harm_all r1).2.2.2.2.1 (lbl j) hj_mem (by
                  have : (arm r1)[(arm r1).length - 1]'(by omega) = (arm r1)[1]'(by omega) := by congr 1
                  rw [this]; exact hadj_ij)
              have hjc : lbl j = c :=
                hj_eq.trans ((show (arm r1)[(arm r1).length - 2]'(by omega) = (arm r1)[0]'(by omega) by congr 1; omega).trans (harm_all r1).2.2.1)
              have hj2 : j.val = 2 := by
                have hc_lbl : lbl ⟨2, by omega⟩ = c := by simp [lbl, (harm_all r2).2.2.1]
                have := hlbl_inj (hjc.trans hc_lbl.symm); exact congrArg Fin.val this
              exact Or.inr (Or.inr (Or.inl ⟨hi1, hj2⟩))
            · by_cases hi2 : i.val = 2
              · have hli2 : lbl i = c := by simp [lbl, hi2, (harm_all r2).2.2.1]
                rw [hli2] at hadj_ij
                have hjNc : lbl j ∈ Nc := mem_filter.mpr ⟨mem_univ _, hadj_ij⟩
                let r := eN.symm ⟨lbl j, hjNc⟩
                have hjr : lbl j = nbr r := by simp [nbr, r]
                have hr_cases : r = r0 ∨ r = r1 ∨ r = r2 := by
                  have h0 := r0.isLt; have h1 := r1.isLt; have h2 := r2.isLt; have h3 := r.isLt
                  have n01 : r0.val ≠ r1.val := fun e => hr01 (Fin.ext e)
                  have n02 : r0.val ≠ r2.val := fun e => hr02 (Fin.ext e)
                  have n12 : r1.val ≠ r2.val := fun e => hr12 (Fin.ext e)
                  rcases (show r.val = r0.val ∨ r.val = r1.val ∨ r.val = r2.val by omega) with h | h | h
                  · exact Or.inl (Fin.ext h)
                  · exact Or.inr (Or.inl (Fin.ext h))
                  · exact Or.inr (Or.inr (Fin.ext h))
                rcases hr_cases with hr | hr | hr
                · rw [hr] at hjr
                  have hj0 : j.val = 0 := congrArg Fin.val (hlbl_inj (hjr.trans (by simp [lbl] : nbr r0 = lbl ⟨0, by omega⟩)))
                  exact Or.inr (Or.inl ⟨hi2, hj0⟩)
                · rw [hr] at hjr
                  have hj1 : j.val = 1 := congrArg Fin.val (hlbl_inj (hjr.trans (by simp [lbl] : nbr r1 = lbl ⟨1, by omega⟩)))
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi2, hj1⟩)))
                · rw [hr] at hjr
                  have hj3 : j.val = 3 := congrArg Fin.val (hlbl_inj (hjr.trans (by simp [lbl, (harm_all r2).2.2.2.1] : nbr r2 = lbl ⟨3, by omega⟩)))
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩)))
              · -- i.val ≥ 3: lbl i = (arm r2)[i.val - 2]
                have hli_eq : lbl i = (arm r2)[i.val - 2]'(by omega) := by simp [lbl, hi0, hi1]
                rw [hli_eq] at hadj_ij
                have hj_mem := harm_closed r2 (i.val - 2) (by omega) (by omega) (lbl j) hadj_ij
                obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hj_mem
                have hj_val : j.val = idx + 2 := by
                  have hlbl_idx : lbl ⟨idx + 2, by omega⟩ = (arm r2)[idx]'hidx_lt := by
                    simp [lbl]
                  have := hlbl_inj (hidx_eq.symm.trans hlbl_idx.symm)
                  exact congrArg Fin.val this
                by_cases hlast : i.val - 2 = (arm r2).length - 1
                · have hj_pred := last_nbr_is_pred α hli hnorm hobtuse (arm r2) (harm_all r2).1 (harm_all r2).2.1
                    (harm_all r2).2.2.2.2.1 (lbl j) hj_mem (by
                      have : (arm r2)[(arm r2).length - 1]'(by omega) = (arm r2)[i.val - 2]'(by omega) := by congr 1; exact hlast.symm
                      rw [this]; exact hadj_ij)
                  rw [← hidx_eq] at hj_pred
                  have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp hj_pred
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩)))
                · have hne_c : (arm r2)[i.val - 2]'(by omega) ≠ c := by
                    intro e
                    have e' : (arm r2)[i.val - 2]'(by omega) = (arm r2)[0]'(by have := harm_len r2; omega) :=
                      e.trans (harm_all r2).2.2.1.symm
                    have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp e'; omega
                  have hdeg2 := hdeg_other _ hne_c
                  let prev := (arm r2)[i.val - 3]'(by omega)
                  let next := (arm r2)[i.val - 1]'(by omega)
                  have hprev : adjD ((arm r2)[i.val - 2]'(by omega)) prev := by
                    have h := (harm_all r2).2.2.2.2.1 (i.val - 3) (by omega)
                    have : (arm r2)[i.val - 3 + 1]'(by omega) = (arm r2)[i.val - 2]'(by omega) := by congr 1; omega
                    rw [this] at h; exact hsym h
                  have hnext : adjD ((arm r2)[i.val - 2]'(by omega)) next := by
                    have h := (harm_all r2).2.2.2.2.1 (i.val - 2) (by omega)
                    have : (arm r2)[i.val - 2 + 1]'(by omega) = (arm r2)[i.val - 1]'(by omega) := by congr 1; omega
                    rw [this] at h; exact h
                  have hpn_ne : prev ≠ next := fun e => by
                    have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp e; omega
                  have hpair_eq : ({prev, next} : Finset (Fin m)) = univ.filter (adjD ((arm r2)[i.val - 2]'(by omega))) :=
                    Finset.eq_of_subset_of_card_le (by
                      intro z hz; simp only [mem_insert, mem_singleton] at hz
                      rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩)
                      (by rw [card_pair hpn_ne]; exact hdeg2)
                  have hj_in : lbl j ∈ ({prev, next} : Finset (Fin m)) := hpair_eq ▸ mem_filter.mpr ⟨mem_univ _, hadj_ij⟩
                  simp only [mem_insert, mem_singleton, ← hidx_eq] at hj_in
                  rcases hj_in with h1 | h2
                  · have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp h1
                    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩)))
                  · have := (List.Nodup.getElem_inj_iff (harm_all r2).2.1).mp h2
                    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩)))
        · rintro (⟨hi0, hj2⟩ | ⟨hi2, hj0⟩ | ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩ | ⟨hi2, hj2, hstep⟩)
          · have h1 : lbl i = nbr r0 := by simp [lbl, hi0]
            have h2 : lbl j = c := by simp [lbl, hj2, (harm_all r2).2.2.1]
            rw [h1, h2]; exact hsym (hnbr_adj r0)
          · have h1 : lbl i = c := by simp [lbl, hi2, (harm_all r2).2.2.1]
            have h2 : lbl j = nbr r0 := by simp [lbl, hj0]
            rw [h1, h2]; exact hnbr_adj r0
          · have h1 : lbl i = nbr r1 := by simp [lbl, hi1]
            have h2 : lbl j = c := by simp [lbl, hj2, (harm_all r2).2.2.1]
            rw [h1, h2]; exact hsym (hnbr_adj r1)
          · have h1 : lbl i = c := by simp [lbl, hi2, (harm_all r2).2.2.1]
            have h2 : lbl j = nbr r1 := by simp [lbl, hj1]
            rw [h1, h2]; exact hnbr_adj r1
          · have h1 : lbl i = (arm r2)[i.val - 2]'(by omega) := by simp [lbl, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
            have h2 : lbl j = (arm r2)[j.val - 2]'(by omega) := by simp [lbl, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
            rw [h1, h2]
            rcases hstep with h12 | h21
            · have h := (harm_all r2).2.2.2.2.1 (i.val - 2) (by omega)
              have heq : (arm r2)[i.val - 2 + 1]'(by omega) = (arm r2)[j.val - 2]'(by omega) := by congr 1; omega
              rw [heq] at h; exact h
            · have h := (harm_all r2).2.2.2.2.1 (j.val - 2) (by omega)
              have heq : (arm r2)[j.val - 2 + 1]'(by omega) = (arm r2)[i.val - 2]'(by omega) := by congr 1; omega
              rw [heq] at h; exact hsym h
      split_ifs with hcond
      · exact (hdot_iff.mpr hcond).2
      · rcases hobtuse (lbl i) (lbl j) hlbl_ne with h0 | h1
        · exact h0
        · exact absurd (hdot_iff.mp ⟨hlbl_ne, h1⟩) hcond
  · -- Case A_m: every vertex has degree ≤ 2!
    push Not at hdeg3
    have hdeg_le2 : ∀ v : Fin m, (univ.filter (adjD v)).card ≤ 2 := fun v => by
      have := hdeg_le3 v; have := hdeg3 v; omega
    -- First extend [0] to find a leaf `a` of degree 1.
    obtain ⟨q0, hq0len, hq0nd, _, hq0ch, hq0max⟩ :=
      extend_simple_path adjD hirr [⟨0, by omega⟩] (by simp) (by simp) (by intro i hi; simp at hi)
    simp only [List.length_singleton] at hq0len
    have hq0_ge2 : 2 ≤ q0.length := by
      by_contra hlt2
      have hlen1 : q0.length = 1 := by omega
      have h1_closed : q0.toFinset = univ := hclosed_univ q0.toFinset
        ⟨q0[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩ (fun a ha y hay => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
          have hi_eq : i = q0.length - 1 := by omega
          subst hi_eq; exact List.mem_toFinset.mpr (hq0max y hay))
      have hcard := congrArg Finset.card h1_closed
      rw [List.toFinset_card_of_nodup hq0nd, card_univ, Fintype.card_fin] at hcard; omega
    let a := q0[q0.length - 1]'(by omega)
    have ha_deg1 : (univ.filter (adjD a)).card = 1 := by
      let pred := q0[q0.length - 2]'(by omega)
      have hpred : adjD a pred := by
        have h := hq0ch (q0.length - 2) (by omega)
        have : q0[q0.length - 2 + 1]'(by omega) = a := by dsimp [a]; congr 1; omega
        rw [this] at h; exact hsym h
      have heq : univ.filter (adjD a) = {pred} := by
        ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hay
          exact last_nbr_is_pred α hli hnorm hobtuse q0 hq0_ge2 hq0nd hq0ch y (hq0max y hay) hay
        · rintro rfl; exact hpred
      rw [heq, card_singleton]
    obtain ⟨q, hqlen, hqnd, hqpref, hqch, hqmax⟩ :=
      extend_simple_path adjD hirr [a] (by simp) (by simp) (by intro i hi; simp at hi)
    simp only [List.length_singleton] at hqlen
    have hq_ge2 : 2 ≤ q.length := by
      by_contra hlt2
      have hlen1 : q.length = 1 := by omega
      have h1_closed : q.toFinset = univ := hclosed_univ q.toFinset
        ⟨q[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩ (fun x hx y hxy => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
          have hi_eq : i = q.length - 1 := by omega
          subst hi_eq; exact List.mem_toFinset.mpr (hqmax y hxy))
      have hcard := congrArg Finset.card h1_closed
      rw [List.toFinset_card_of_nodup hqnd, card_univ, Fintype.card_fin] at hcard; omega
    have hq0_eq : q[0]'(by omega) = a := by simpa using hqpref 0 (by simp)
    have hq_univ : q.toFinset = univ := by
      refine hclosed_univ q.toFinset ⟨a, List.mem_toFinset.mpr (hq0_eq ▸ List.getElem_mem _)⟩ ?_
      intro x hx y hxy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : adjD a (q[1]'(by omega)) := hq0_eq ▸ hqch 0 (by omega)
        have hsub : ({q[1]'(by omega)} : Finset (Fin m)) ⊆ univ.filter (adjD a) := by
          intro z hz; rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, h1⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_singleton, ha_deg1])
        have hy1 : y ∈ ({q[1]'(by omega)} : Finset (Fin m)) := heq ▸ mem_filter.mpr ⟨mem_univ _, hq0_eq ▸ hxy⟩
        rw [mem_singleton.mp hy1]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      · by_cases hlast : i = q.length - 1
        · subst hlast; exact List.mem_toFinset.mpr (hqmax y hxy)
        · let prev := q[i - 1]'(by omega); let next := q[i + 1]'(by omega)
          have hprev : adjD (q[i]'hi) prev := by
            have h := hqch (i - 1) (by omega)
            have : q[i - 1 + 1]'(by omega) = q[i]'hi := by congr 1; omega
            rw [this] at h; exact hsym h
          have hnext : adjD (q[i]'hi) next := hqch i (by omega)
          have hpn : prev ≠ next := fun e => by have := (List.Nodup.getElem_inj_iff hqnd).mp e; omega
          have hsub_pn : ({prev, next} : Finset (Fin m)) ⊆ univ.filter (adjD (q[i]'hi)) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨mem_univ _, hprev⟩
            · exact mem_filter.mpr ⟨mem_univ _, hnext⟩
          have heq := Finset.eq_of_subset_of_card_le hsub_pn (by rw [card_pair hpn]; exact hdeg_le2 (q[i]'hi))
          have hyin : y ∈ ({prev, next} : Finset (Fin m)) := heq ▸ mem_filter.mpr ⟨mem_univ _, hxy⟩
          simp only [mem_insert, mem_singleton] at hyin
          rcases hyin with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
    have hq_len_m : q.length = m := by
      have hcard := congrArg Finset.card hq_univ
      rw [List.toFinset_card_of_nodup hqnd, card_univ, Fintype.card_fin] at hcard; exact hcard
    let lbl : Fin m → Fin m := fun idx => q[idx.val]'(by omega)
    have hlbl_inj : Function.Injective lbl := fun i j hij => by
      have := (List.Nodup.getElem_inj_iff hqnd).mp hij; ext; exact this
    let eL : Fin m ≃ Fin m := Equiv.ofBijective lbl (Finite.injective_iff_bijective.mp hlbl_inj)
    let stdA : Fin m → Fin (m + 1) → ℤ := fun idx k =>
      (if k.val = idx.val then 1 else 0) - (if k.val = idx.val + 1 then 1 else 0)
    refine ⟨fun v => stdA (eL.symm v), fun v1 v2 => ?_⟩
    set i := eL.symm v1; set j := eL.symm v2
    have hv1 : v1 = lbl i := (eL.apply_symm_apply v1).symm
    have hv2 : v2 = lbl j := (eL.apply_symm_apply v2).symm
    rw [hv1, hv2]
    have hstd_dot : ∑ k : Fin (m + 1), (stdA i k : ℝ) * (stdA j k : ℝ) =
        if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
      have hkd : ∀ a b : ℕ, a < m + 1 → b < m + 1 →
          ∑ k : Fin (m + 1), (if k.val = a then (1 : ℝ) else 0) * (if k.val = b then (1 : ℝ) else 0) =
            if a = b then 1 else 0 := by
        intro a b ha hb
        have h1 : ∀ k : Fin (m + 1), (if k.val = a then (1 : ℝ) else 0) * (if k.val = b then (1 : ℝ) else 0) =
            if k = ⟨a, ha⟩ then (if a = b then 1 else 0) else 0 := by
          intro k; by_cases hka : k.val = a
          · have hke : k = ⟨a, ha⟩ := Fin.ext hka
            subst hke; by_cases hab : a = b <;> simp [hab]
          · have hke : k ≠ ⟨a, ha⟩ := fun e => hka (congrArg Fin.val e)
            simp [hka, hke]
        simp_rw [h1]; simp
      dsimp [stdA]; simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
      simp_rw [sub_mul, mul_sub, sum_sub_distrib]
      rw [hkd i.val j.val (by omega) (by omega), hkd i.val (j.val + 1) (by omega) (by omega),
          hkd (i.val + 1) j.val (by omega) (by omega), hkd (i.val + 1) (j.val + 1) (by omega) (by omega)]
      by_cases hij : i = j
      · rw [hij]; simp [show j.val ≠ j.val + 1 by omega, show j.val + 1 ≠ j.val by omega]; norm_num
      · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
        have hne' : i.val + 1 ≠ j.val + 1 := by omega
        by_cases h1 : i.val + 1 = j.val
        · have h1a : i.val ≠ j.val + 1 := by omega
          rw [if_neg hij, if_neg hne, if_neg h1a, if_pos h1, if_neg hne', if_pos (Or.inl h1)]; norm_num
        · by_cases h2 : j.val + 1 = i.val
          · have h2a : i.val + 1 ≠ j.val := by omega
            rw [if_neg hij, if_neg hne, if_pos h2.symm, if_neg h2a, if_neg hne', if_pos (Or.inr h2)]; norm_num
          · have h3a : i.val ≠ j.val + 1 := by omega
            have h3b : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
            rw [if_neg hij, if_neg hne, if_neg h3a, if_neg h1, if_neg hne', if_neg h3b]; norm_num
    dsimp only; rw [show eL.symm (lbl i) = i from eL.symm_apply_apply i,
      show eL.symm (lbl j) = j from eL.symm_apply_apply j, hstd_dot]
    by_cases hij : i = j
    · rw [hij]; simp [hnorm]
    · simp only [hij, ↓reduceIte]
      have hlbl_ne : lbl i ≠ lbl j := fun e => hij (hlbl_inj e)
      have hdot_iff : adjD (lbl i) (lbl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
        constructor
        · intro hadj_ij
          by_cases hi0 : i.val = 0
          · have h1 : adjD a (q[1]'(by omega)) := hq0_eq ▸ hqch 0 (by omega)
            have hsub : ({q[1]'(by omega)} : Finset (Fin m)) ⊆ univ.filter (adjD a) := fun z hz => by
              rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, h1⟩
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_singleton, ha_deg1])
            have hli : lbl i = a := by dsimp [lbl]; rw [← hq0_eq]; congr 1
            have hy1 : lbl j ∈ ({q[1]'(by omega)} : Finset (Fin m)) := heq ▸ mem_filter.mpr ⟨mem_univ _, hli ▸ hadj_ij⟩
            have hj1 := (List.Nodup.getElem_inj_iff hqnd).mp (mem_singleton.mp hy1)
            exact Or.inl (by omega)
          · by_cases hlast : i.val = q.length - 1
            · have hj_pred := last_nbr_is_pred α hli hnorm hobtuse q hq_ge2 hqnd hqch (lbl j)
                (List.getElem_mem _) (by
                  have : q[q.length - 1]'(by omega) = lbl i := by dsimp [lbl]; congr 1; exact hlast.symm
                  rw [this]; exact hadj_ij)
              have := (List.Nodup.getElem_inj_iff hqnd).mp hj_pred
              exact Or.inr (by omega)
            · let prev := q[i.val - 1]'(by omega); let next := q[i.val + 1]'(by omega)
              have hprev : adjD (lbl i) prev := by
                have h := hqch (i.val - 1) (by omega)
                have : q[i.val - 1 + 1]'(by omega) = lbl i := by dsimp [lbl]; congr 1; omega
                rw [this] at h; exact hsym h
              have hnext : adjD (lbl i) next := hqch i.val (by omega)
              have hpn : prev ≠ next := fun e => by have := (List.Nodup.getElem_inj_iff hqnd).mp e; omega
              have hsub_pn : ({prev, next} : Finset (Fin m)) ⊆ univ.filter (adjD (lbl i)) := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, hprev⟩
                · exact mem_filter.mpr ⟨mem_univ _, hnext⟩
              have heq := Finset.eq_of_subset_of_card_le hsub_pn (by rw [card_pair hpn]; exact hdeg_le2 (lbl i))
              have hyin : lbl j ∈ ({prev, next} : Finset (Fin m)) := heq ▸ mem_filter.mpr ⟨mem_univ _, hadj_ij⟩
              simp only [mem_insert, mem_singleton] at hyin
              rcases hyin with h1 | h2
              · have := (List.Nodup.getElem_inj_iff hqnd).mp h1; exact Or.inr (by omega)
              · have := (List.Nodup.getElem_inj_iff hqnd).mp h2; exact Or.inl (by omega)
        · rintro (h12 | h21)
          · have h := hqch i.val (by omega)
            have : q[i.val + 1]'(by omega) = lbl j := by dsimp [lbl]; congr 1
            rw [this] at h; exact h
          · have h := hqch j.val (by omega)
            have : q[j.val + 1]'(by omega) = lbl i := by dsimp [lbl]; congr 1
            rw [this] at h; exact hsym h
      split_ifs with hcond
      · exact (hdot_iff.mpr hcond).2
      · rcases hobtuse (lbl i) (lbl j) hlbl_ne with h0 | h1
        · exact h0
        · exact absurd (hdot_iff.mp ⟨hlbl_ne, h1⟩) hcond

set_option maxHeartbeats 4000000 in
/-- Final Stage 2 theorem: from the actual Deficit-19 root vectors `u : R → P → ℝ`,
construct a connected simple graph `G = (V, E)` on `|V| ≤ 20` active coordinates with
distinct 2-element supports `e1 p ≠ e2 p` and exact Gram match `u p ↔ e_{e1 p} + e_{e2 p}`! -/
theorem unsignedEdgeModelOfRank
    {R P : Type*} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    (u : R → P → ℝ) (adj : R → R → Prop) [DecidableRel adj]
    (hnorm : ∀ p, dot (u p) (u p) = 2)
    (hgram : ∀ p q, p ≠ q → dot (u p) (u q) = 0 ∨ dot (u p) (u q) = 1)
    (hadj : ∀ p q, adj p q ↔ p ≠ q ∧ dot (u p) (u q) = 1)
    (hrank12 : 12 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range u)))
    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ 20)
    (hdeg : ∀ p, 5 ≤ (univ.filter (adj p)).card)
    (hcomm4 : ∀ p q, p ≠ q → ¬ adj p q → (univ.filter (adj p) ∩ univ.filter (adj q)).card ≤ 4)
    (hconnR : ∀ p q : R, ∃ k, Walk adj k p q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (e1 e2 : R → V),
      Fintype.card V ≤ 21 ∧
      (∀ p, e1 p ≠ e2 p) ∧
      (∀ p q : R, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q) ∧
      (∀ p q : R, dot (u p) (u q) =
        dot (fun v : V => (if v = e1 p then (1 : ℝ) else 0) + (if v = e2 p then 1 else 0))
            (fun v : V => (if v = e1 q then (1 : ℝ) else 0) + (if v = e2 q then 1 else 0))) ∧
      (∀ v : V, ∃ p : R, e1 p = v ∨ e2 p = v) ∧
      (∀ v1 v2 : V, ∃ k, Walk (fun a b : V => ∃ p : R, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)) k v1 v2) := by
  classical
  obtain ⟨m, α, hα_li, hα_norm, hα_obtuse, hu_span, hα_in_span, hconnD⟩ :=
    exists_connected_simple_basis u adj hnorm hgram hadj hconnR
  have hspan : Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range α) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩
      obtain ⟨c, hc⟩ := hu_span p; rw [hc]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hα_in_span i
  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = m := by
    rw [hspan, finrank_span_eq_card hα_li, Fintype.card_fin]
  have hm_ge12 : 12 ≤ m := hrank ▸ hrank12
  have hm_le20 : m ≤ 20 := hrank ▸ hdim
  -- Apply dynkin_integral_model!
  obtain ⟨emb, hemb⟩ := dynkin_integral_model hm_ge12 α hα_li hα_norm hα_obtuse hconnD
  -- Transfer every u p to an integral vector z p : Fin (m + 1) → ℤ!
  let coeff : R → Fin m → ℤ := fun p => (hu_span p).choose
  have hcoeff : ∀ p, u p = ∑ i : Fin m, (coeff p i : ℝ) • α i := fun p => (hu_span p).choose_spec
  let z : R → Fin (m + 1) → ℤ := fun p k => ∑ i : Fin m, coeff p i * emb i k
  have hz_gram : ∀ p q : R, dot (u p) (u q) = ∑ k : Fin (m + 1), (z p k : ℝ) * (z q k : ℝ) := by
    intro p q
    rw [hcoeff p, hcoeff q, dot_sum_left]
    simp_rw [dot_sum_right, dot_smul_left, dot_smul_right, hemb]
    calc ∑ i : Fin m, ∑ j : Fin m, (coeff p i : ℝ) * ((coeff q j : ℝ) * ∑ k : Fin (m + 1), (emb i k : ℝ) * (emb j k : ℝ))
        = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin (m + 1), (coeff p i : ℝ) * (emb i k : ℝ) * ((coeff q j : ℝ) * (emb j k : ℝ)) := by
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [mul_sum, mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin (m + 1), ∑ i : Fin m, ∑ j : Fin m, (coeff p i : ℝ) * (emb i k : ℝ) * ((coeff q j : ℝ) * (emb j k : ℝ)) := by
          trans (∑ i : Fin m, ∑ k : Fin (m + 1), ∑ j : Fin m, (coeff p i : ℝ) * (emb i k : ℝ) * ((coeff q j : ℝ) * (emb j k : ℝ)))
          · exact sum_congr rfl fun i _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ k : Fin (m + 1), (z p k : ℝ) * (z q k : ℝ) := by
          apply sum_congr rfl; intro k _
          dsimp [z]; push_cast; rw [sum_mul_sum]
  have hz_gram_int : ∀ p q : R, dot (u p) (u q) = ((∑ k : Fin (m + 1), z p k * z q k : ℤ) : ℝ) := fun p q => by
    rw [hz_gram p q]; push_cast; rfl
  let supp : R → Finset (Fin (m + 1)) := fun p => univ.filter fun k => z p k ≠ 0
  have hz_sq2 : ∀ p : R, ∑ k : Fin (m + 1), z p k * z p k = 2 := fun p => by
    have h := hz_gram_int p p; rw [hnorm p] at h; exact_mod_cast h.symm
  have hz_entry : ∀ p k, z p k = -1 ∨ z p k = 0 ∨ z p k = 1 := fun p k => by
    have hle : z p k * z p k ≤ 2 := by
      rw [← hz_sq2 p]; exact Finset.single_le_sum (fun a _ => mul_self_nonneg (z p a)) (mem_univ k)
    rcases le_or_gt (z p k) (-2) with h1 | h1
    · nlinarith
    · rcases le_or_gt 2 (z p k) with h2 | h2
      · nlinarith
      · omega
  have hsupp_card : ∀ p : R, (supp p).card = 2 := fun p => by
    have hsum : ∑ k : Fin (m + 1), z p k * z p k = ((supp p).card : ℤ) := by
      have h1 : ∀ k : Fin (m + 1), z p k * z p k = if z p k ≠ 0 then 1 else 0 := fun k => by
        rcases hz_entry p k with h | h | h <;> simp [h]
      rw [sum_congr rfl fun k _ => h1 k, sum_boole]
    have h2 := hz_sq2 p; rw [hsum] at h2; exact_mod_cast h2
  -- No two distinct roots share the same 2-element support!
  have hno_twin : ∀ p q : R, supp p = supp q → p = q := by
    intro p q hsup
    by_contra hpq
    obtain ⟨a, b, hab, hsp⟩ := Finset.card_eq_two.mp (hsupp_card p)
    have hsq : supp q = {a, b} := hsup.symm.trans hsp
    have hza_p : z p a = 1 ∨ z p a = -1 := by
      have hm : a ∈ supp p := hsp ▸ mem_insert_self a {b}
      have hne := (mem_filter.mp hm).2; rcases hz_entry p a with h | h | h <;> tauto
    have hzb_p : z p b = 1 ∨ z p b = -1 := by
      have hm : b ∈ supp p := hsp ▸ mem_insert_of_mem (mem_singleton_self b)
      have hne := (mem_filter.mp hm).2; rcases hz_entry p b with h | h | h <;> tauto
    have hza_q : z q a = 1 ∨ z q a = -1 := by
      have hm : a ∈ supp q := hsq ▸ mem_insert_self a {b}
      have hne := (mem_filter.mp hm).2; rcases hz_entry q a with h | h | h <;> tauto
    have hzb_q : z q b = 1 ∨ z q b = -1 := by
      have hm : b ∈ supp q := hsq ▸ mem_insert_of_mem (mem_singleton_self b)
      have hne := (mem_filter.mp hm).2; rcases hz_entry q b with h | h | h <;> tauto
    have hdot_pq : ∑ k : Fin (m + 1), z p k * z q k = z p a * z q a + z p b * z q b := by
      have h0 : ∀ k : Fin (m + 1), k ∉ ({a, b} : Finset (Fin (m + 1))) → z p k * z q k = 0 := fun k hk => by
        have hnot : k ∉ supp p := hsp ▸ hk
        have : z p k = 0 := by by_contra hne; exact hnot (mem_filter.mpr ⟨mem_univ _, hne⟩)
        rw [this, zero_mul]
      rw [← sum_subset (subset_univ {a, b}) (fun k _ hk => h0 k hk), sum_pair hab]
    have hdot01 : z p a * z q a + z p b * z q b = 0 ∨ z p a * z q a + z p b * z q b = 1 := by
      have h := hz_gram_int p q; rw [hdot_pq] at h
      rcases hgram p q hpq with h0 | h1
      · left; rw [h0] at h; exact_mod_cast h.symm
      · right; rw [h1] at h; exact_mod_cast h.symm
    have hprod_sum0 : z p a * z q a + z p b * z q b = 0 := by
      rcases hdot01 with h0 | h1
      · exact h0
      · exfalso
        rcases hza_p with h1' | h1' <;> rcases hza_q with h2' | h2' <;>
        rcases hzb_p with h3' | h3' <;> rcases hzb_q with h4' | h4' <;>
        (rw [h1', h2', h3', h4'] at h1; norm_num at h1)
    have hnot_adj : ¬ adj p q := fun h => by
      have h1 := ((hadj p q).mp h).2; rw [hz_gram_int, hdot_pq, hprod_sum0] at h1; norm_num at h1
    have hswap_wlog : ∃ i j : Fin (m + 1), i ≠ j ∧ supp p = {i, j} ∧ supp q = {i, j} ∧
        z p i = z q i ∧ z p j = -z q j := by
      by_cases hs : z p a = z q a
      · refine ⟨a, b, hab, hsp, hsq, hs, ?_⟩
        rcases hza_p with h1 | h1 <;> rcases hzb_p with h3 | h3 <;> rcases hzb_q with h4 | h4 <;>
        (rw [← hs, h1, h3, h4] at hprod_sum0; try norm_num at hprod_sum0; try omega)
      · refine ⟨b, a, hab.symm, by rw [hsp, pair_comm], by rw [hsq, pair_comm], ?_, ?_⟩ <;>
        (rcases hza_p with h1 | h1 <;> rcases hza_q with h2 | h2 <;>
         rcases hzb_p with h3 | h3 <;> rcases hzb_q with h4 | h4 <;>
         (rw [h1, h2, h3, h4] at hprod_sum0; rw [h1, h2] at hs; try norm_num at hprod_sum0; try omega))
    obtain ⟨i, j, hij, hsp', hsq', hsame, hopp⟩ := hswap_wlog
    -- Every neighbor r of p in adj is ALSO a neighbor of q!
    have hnbr_sub : univ.filter (adj p) ⊆ univ.filter (adj p) ∩ univ.filter (adj q) := by
      intro r hr
      have hpr : adj p r := (mem_filter.mp hr).2
      have hne_pr : p ≠ r := ((hadj p r).mp hpr).1
      have hne_qr : q ≠ r := fun e => hnot_adj (e ▸ hpr)
      refine mem_inter.mpr ⟨hr, mem_filter.mpr ⟨mem_univ _, (hadj q r).mpr ⟨hne_qr, ?_⟩⟩⟩
      have hdot_pr : ∑ k : Fin (m + 1), z p k * z r k = z p i * z r i + z p j * z r j := by
        have h0 : ∀ k : Fin (m + 1), k ∉ ({i, j} : Finset (Fin (m + 1))) → z p k * z r k = 0 := fun k hk => by
          have : z p k = 0 := by by_contra hne; exact (hsp' ▸ hk) (mem_filter.mpr ⟨mem_univ _, hne⟩)
          rw [this, zero_mul]
        rw [← sum_subset (subset_univ {i, j}) (fun k _ hk => h0 k hk), sum_pair hij]
      have hdot_qr : ∑ k : Fin (m + 1), z q k * z r k = z q i * z r i + z q j * z r j := by
        have h0 : ∀ k : Fin (m + 1), k ∉ ({i, j} : Finset (Fin (m + 1))) → z q k * z r k = 0 := fun k hk => by
          have : z q k = 0 := by by_contra hne; exact (hsq' ▸ hk) (mem_filter.mpr ⟨mem_univ _, hne⟩)
          rw [this, zero_mul]
        rw [← sum_subset (subset_univ {i, j}) (fun k _ hk => h0 k hk), sum_pair hij]
      have hpr1 : z p i * z r i + z p j * z r j = 1 := by
        have h := hz_gram_int p r; rw [((hadj p r).mp hpr).2, hdot_pr] at h; exact_mod_cast h.symm
      have hqr01 : z q i * z r i + z q j * z r j = 0 ∨ z q i * z r i + z q j * z r j = 1 := by
        have h := hz_gram_int q r; rw [hdot_qr] at h
        rcases hgram q r hne_qr with h0 | h1
        · left; rw [h0] at h; exact_mod_cast h.symm
        · right; rw [h1] at h; exact_mod_cast h.symm
      have hqr1 : z q i * z r i + z q j * z r j = 1 := by
        have hzi_p : z p i = 1 ∨ z p i = -1 := by
          have hm : i ∈ supp p := hsp' ▸ mem_insert_self i {j}
          have hne := (mem_filter.mp hm).2; rcases hz_entry p i with h | h | h <;> tauto
        have hzj_p : z p j = 1 ∨ z p j = -1 := by
          have hm : j ∈ supp p := hsp' ▸ mem_insert_of_mem (mem_singleton_self j)
          have hne := (mem_filter.mp hm).2; rcases hz_entry p j with h | h | h <;> tauto
        have hqi : z q i = z p i := hsame.symm
        have hqj : z q j = -z p j := by omega
        rw [hqi, hqj] at hqr01 ⊢
        rcases hzi_p with h1 | h1 <;> rcases hzj_p with h2 | h2 <;>
        rcases hz_entry r i with h3 | h3 | h3 <;> rcases hz_entry r j with h4 | h4 | h4 <;>
        (rw [h1, h2, h3, h4] at hpr1 hqr01 ⊢; try norm_num at hpr1; try norm_num at hqr01; try norm_num)
      rw [hz_gram_int, hdot_qr, hqr1]; norm_num
    have hmin := hdeg p
    have h4 := hcomm4 p q hpq hnot_adj
    have hle := card_le_card hnbr_sub
    omega
  -- Sign alignment at every active coordinate!
  let Vset : Finset (Fin (m + 1)) := univ.filter fun k => ∃ p : R, z p k ≠ 0
  let V := { k : Fin (m + 1) // k ∈ Vset }
  have hV_card : Fintype.card V ≤ 21 := by
    rw [Fintype.card_coe]
    have hle : Vset.card ≤ Fintype.card (Fin (m + 1)) := card_le_univ _
    rw [Fintype.card_fin] at hle; omega
  let wit : V → R := fun v => (mem_filter.mp v.2).2.choose
  have hwit : ∀ v : V, z (wit v) v.1 ≠ 0 := fun v => (mem_filter.mp v.2).2.choose_spec
  let sgn : V → ℤ := fun v => z (wit v) v.1
  have hsgn_pm : ∀ v : V, sgn v = 1 ∨ sgn v = -1 := fun v => by
    have hne := hwit v; rcases hz_entry (wit v) v.1 with h | h | h <;> tauto
  have hsgn_align : ∀ (p : R) (v : V), z p v.1 ≠ 0 → z p v.1 = sgn v := by
    intro p v hzp
    by_cases heq : p = wit v
    · subst heq; rfl
    · have hsupp_ne : supp p ≠ supp (wit v) := fun h => heq (hno_twin p (wit v) h)
      -- Their supports intersect at v.1, and cannot have size 2 intersection (since both have size 2 and are unequal),
      -- so supp p ∩ supp (wit v) = {v.1}!
      have hv_in : v.1 ∈ supp p ∩ supp (wit v) :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzp⟩, mem_filter.mpr ⟨mem_univ _, hwit v⟩⟩
      have hinter_eq : supp p ∩ supp (wit v) = {v.1} := by
        have hlt2 : (supp p ∩ supp (wit v)).card < 2 := by
          by_contra hge2
          have heq1 : supp p ∩ supp (wit v) = supp p :=
            Finset.eq_of_subset_of_card_le inter_subset_left (by rw [hsupp_card p]; omega)
          have heq2 : supp p ∩ supp (wit v) = supp (wit v) :=
            Finset.eq_of_subset_of_card_le inter_subset_right (by rw [hsupp_card (wit v)]; omega)
          exact hsupp_ne (heq1.symm.trans heq2)
        have hcard1 : (supp p ∩ supp (wit v)).card = 1 := by
          have := card_pos.mpr ⟨v.1, hv_in⟩; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hcard1
        rw [hx] at hv_in ⊢; rw [mem_singleton.mp hv_in]
      have hdot_eq : ∑ k : Fin (m + 1), z p k * z (wit v) k = z p v.1 * sgn v := by
        have h0 : ∀ k : Fin (m + 1), k ≠ v.1 → z p k * z (wit v) k = 0 := fun k hk => by
          by_contra hne0
          have h1 : z p k ≠ 0 := left_ne_zero_of_mul hne0
          have h2 : z (wit v) k ≠ 0 := right_ne_zero_of_mul hne0
          have hmem : k ∈ supp p ∩ supp (wit v) :=
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
          rw [hinter_eq, mem_singleton] at hmem; exact hk hmem
        rw [Finset.sum_eq_single v.1 (fun k _ hk => h0 k hk) (fun h => absurd (mem_univ _) h)]
      have hdot01 : z p v.1 * sgn v = 0 ∨ z p v.1 * sgn v = 1 := by
        have h := hz_gram_int p (wit v); rw [hdot_eq] at h
        rcases hgram p (wit v) heq with h0 | h1
        · left; rw [h0] at h; exact_mod_cast h.symm
        · right; rw [h1] at h; exact_mod_cast h.symm
      rcases hsgn_pm v with h1 | h1 <;> rcases hz_entry p v.1 with h2 | h2 | h2
      · exact absurd hdot01 (by rw [h1, h2]; decide)
      · exact absurd h2 hzp
      · rw [h1, h2]
      · rw [h1, h2]
      · exact absurd h2 hzp
      · exact absurd hdot01 (by rw [h1, h2]; decide)
  -- Extract e1 p ≠ e2 p : V for every p : R!
  have hpair_ex : ∀ p : R, ∃ a b : V, a ≠ b ∧ supp p = {a.1, b.1} := by
    intro p
    obtain ⟨a, b, hab, hsp⟩ := Finset.card_eq_two.mp (hsupp_card p)
    have ha_supp : a ∈ supp p := hsp ▸ mem_insert_self a {b}
    have hb_supp : b ∈ supp p := hsp ▸ mem_insert_of_mem (mem_singleton_self b)
    have haV : a ∈ Vset := mem_filter.mpr ⟨mem_univ _, p, (mem_filter.mp ha_supp).2⟩
    have hbV : b ∈ Vset := mem_filter.mpr ⟨mem_univ _, p, (mem_filter.mp hb_supp).2⟩
    exact ⟨⟨a, haV⟩, ⟨b, hbV⟩, fun e => hab (congrArg Subtype.val e), hsp⟩
  let e1 : R → V := fun p => (hpair_ex p).choose
  let e2 : R → V := fun p => (hpair_ex p).choose_spec.choose
  have he12_ne : ∀ p : R, e1 p ≠ e2 p := fun p => (hpair_ex p).choose_spec.choose_spec.1
  have hsupp_e12 : ∀ p : R, supp p = {(e1 p).1, (e2 p).1} := fun p => (hpair_ex p).choose_spec.choose_spec.2
  have hpair_uniq : ∀ p q : R, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q := by
    intro p q; constructor
    · intro h; apply hno_twin; rw [hsupp_e12 p, hsupp_e12 q]
      have := congrArg (Finset.image Subtype.val) h
      simpa using this
    · rintro rfl; rfl
  have hz_eq_sgn : ∀ (p : R) (v : V), z p v.1 =
      sgn v * ((if v = e1 p then 1 else 0) + (if v = e2 p then 1 else 0)) := by
    intro p v
    by_cases hv1 : v = e1 p
    · subst hv1
      have hne2 : e1 p ≠ e2 p := he12_ne p
      have hm1 : (e1 p).1 ∈ supp p := hsupp_e12 p ▸ mem_insert_self _ _
      have hzp : z p (e1 p).1 ≠ 0 := (mem_filter.mp hm1).2
      rw [if_pos rfl, if_neg hne2, hsgn_align p (e1 p) hzp]; ring
    · by_cases hv2 : v = e2 p
      · subst hv2
        have hm2 : (e2 p).1 ∈ supp p := hsupp_e12 p ▸ mem_insert_of_mem (mem_singleton_self _)
        have hzp : z p (e2 p).1 ≠ 0 := (mem_filter.mp hm2).2
        rw [if_neg hv1, if_pos rfl, hsgn_align p (e2 p) hzp]; ring
      · rw [if_neg hv1, if_neg hv2]; simp only [add_zero, mul_zero]
        by_contra hzp
        have hmem : v.1 ∈ supp p := mem_filter.mpr ⟨mem_univ _, hzp⟩
        rw [hsupp_e12 p, mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hv1 (Subtype.ext h1)
        · exact hv2 (Subtype.ext h2)
  have hgram_final : ∀ p q : R, dot (u p) (u q) =
      dot (fun v : V => (if v = e1 p then (1 : ℝ) else 0) + (if v = e2 p then 1 else 0))
          (fun v : V => (if v = e1 q then (1 : ℝ) else 0) + (if v = e2 q then 1 else 0)) := by
    intro p q
    rw [hz_gram p q]
    have h0_out : ∀ k : Fin (m + 1), k ∉ Vset → (z p k : ℝ) * (z q k : ℝ) = 0 := fun k hk => by
      have : z p k = 0 := by by_contra hne; exact hk (mem_filter.mpr ⟨mem_univ _, p, hne⟩)
      simp [this]
    rw [← sum_subset (subset_univ Vset) (fun k _ hk => h0_out k hk)]
    dsimp [dot]
    refine Finset.sum_bij (fun k hk => (⟨k, hk⟩ : V)) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun v _ => ⟨v.1, v.2, rfl⟩) (fun k hk => ?_)
    let v : V := ⟨k, hk⟩
    change (z p v.1 : ℝ) * (z q v.1 : ℝ) = _
    rw [hz_eq_sgn p v, hz_eq_sgn q v]
    have hsq1 : (sgn v : ℝ) * (sgn v : ℝ) = 1 := by rcases hsgn_pm v with h | h <;> simp [h]
    push_cast; linear_combination ((if v = e1 p then (1 : ℝ) else 0) + (if v = e2 p then 1 else 0)) *
      ((if v = e1 q then (1 : ℝ) else 0) + (if v = e2 q then 1 else 0)) * hsq1
  have hactive : ∀ v : V, ∃ p : R, e1 p = v ∨ e2 p = v := fun v => by
    refine ⟨wit v, ?_⟩
    have hmem : v.1 ∈ supp (wit v) := mem_filter.mpr ⟨mem_univ _, hwit v⟩
    rw [hsupp_e12 (wit v), mem_insert, mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (Subtype.ext h1.symm)
    · exact Or.inr (Subtype.ext h2.symm)
  let adjG : V → V → Prop := fun a b => ∃ p : R, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)
  have hconnG : ∀ v1 v2 : V, ∃ k, Walk adjG k v1 v2 := by
    intro v1 v2
    obtain ⟨p1, hp1⟩ := hactive v1
    obtain ⟨p2, hp2⟩ := hactive v2
    -- First show if adj p q then e1 p, e2 p can reach e1 q, e2 q in adjG!
    have hstep : ∀ {p q : R}, adj p q → ∃ k, Walk adjG k (e1 p) (e1 q) := by
      intro p q hpq
      have h1 := ((hadj p q).mp hpq).2
      rw [hgram_final p q] at h1
      -- Since dot of 2-element indicator vectors is 1, they share a common endpoint!
      have hshare : e1 p = e1 q ∨ e1 p = e2 q ∨ e2 p = e1 q ∨ e2 p = e2 q := by
        by_contra hnone; push Not at hnone
        have h0 : dot (fun v : V => (if v = e1 p then (1 : ℝ) else 0) + (if v = e2 p then 1 else 0))
            (fun v : V => (if v = e1 q then (1 : ℝ) else 0) + (if v = e2 q then 1 else 0)) = 0 := by
          dsimp [dot]; apply sum_eq_zero; intro v _
          by_cases h1 : v = e1 p
          · have h3 : v ≠ e1 q := fun e => hnone.1 (h1.symm.trans e)
            have h4 : v ≠ e2 q := fun e => hnone.2.1 (h1.symm.trans e)
            rw [if_pos h1, if_neg h3, if_neg h4]; ring
          · by_cases h2 : v = e2 p
            · have h3 : v ≠ e1 q := fun e => hnone.2.2.1 (h2.symm.trans e)
              have h4 : v ≠ e2 q := fun e => hnone.2.2.2 (h2.symm.trans e)
              rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]; ring
            · rw [if_neg h1, if_neg h2]; ring
        linarith
      rcases hshare with h | h | h | h
      · exact ⟨0, h ▸ Walk.nil _⟩
      · exact ⟨1, Walk.cons ⟨q, Or.inr ⟨rfl, h.symm⟩⟩ (Walk.nil _)⟩
      · exact ⟨1, Walk.cons ⟨p, Or.inl ⟨rfl, h⟩⟩ (Walk.nil _)⟩
      · exact ⟨2, Walk.cons ⟨p, Or.inl ⟨rfl, h⟩⟩ (Walk.cons ⟨q, Or.inr ⟨rfl, rfl⟩⟩ (Walk.nil _))⟩
    obtain ⟨n, wn⟩ := hconnR p1 p2
    have hwalk_p : ∀ {n : ℕ} {a b : R}, Walk adj n a b → ∃ k, Walk adjG k (e1 a) (e1 b) := by
      intro n a b w; induction w with
      | nil _ => exact ⟨0, Walk.nil _⟩
      | @cons _ x y _ hxy _ ih =>
        obtain ⟨k1, w1⟩ := hstep hxy; obtain ⟨k2, w2⟩ := ih; exact ⟨k1 + k2, w1.append w2⟩
    obtain ⟨k0, w0⟩ := hwalk_p wn
    have hv1_to_e1 : ∃ k, Walk adjG k v1 (e1 p1) := by
      rcases hp1 with rfl | rfl
      · exact ⟨0, Walk.nil _⟩
      · exact ⟨1, Walk.cons ⟨p1, Or.inr ⟨rfl, rfl⟩⟩ (Walk.nil _)⟩
    have he1_to_v2 : ∃ k, Walk adjG k (e1 p2) v2 := by
      rcases hp2 with rfl | rfl
      · exact ⟨0, Walk.nil _⟩
      · exact ⟨1, Walk.cons ⟨p2, Or.inl ⟨rfl, rfl⟩⟩ (Walk.nil _)⟩
    obtain ⟨k1, w1⟩ := hv1_to_e1; obtain ⟨k2, w2⟩ := he1_to_v2
    exact ⟨k1 + k0 + k2, (w1.append w0).append w2⟩
  exact ⟨V, inferInstance, inferInstance, e1, e2, hV_card, he12_ne, hpair_uniq, hgram_final, hactive, hconnG⟩

end ADEModel

end Order12.Deficit19Roots

namespace Order12.Deficit20

open Finset Order12.Deficit19

theorem rootUnsignedCoordinates {R P : Type} [Fintype R] [Fintype P]
    [DecidableEq R] [DecidableEq P]
    (u : R → P → ℝ) (v : P → ℝ) (adj : R → R → Prop) [DecidableRel adj]
    (hnorm : ∀ p, dot (u p) (u p) = 2)
    (hgram : ∀ p q, p ≠ q → dot (u p) (u q) = 0 ∨ dot (u p) (u q) = 1)
    (hcommon : ∀ p, dot v (u p) = 2)
    (hadj : ∀ p q, adj p q ↔ p ≠ q ∧ dot (u p) (u q) = 1)
    (h70 : 70 ≤ Fintype.card R)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ 20)
    (hdeg : ∀ p, 5 ≤ (univ.filter (adj p)).card)
    (hcomm4 : ∀ p q, p ≠ q → ¬ adj p q → (univ.filter (adj p) ∩ univ.filter (adj q)).card ≤ 4)
    (hconnR : ∀ p q : R, ∃ k, Walk adj k p q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (e1 e2 : R → V),
      Fintype.card V ≤ 21 ∧
      (∀ p, e1 p ≠ e2 p) ∧
      (∀ p q : R, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q) ∧
      (∀ p q : R, dot (u p) (u q) =
        dot (fun k : V => (if k = e1 p then (1 : ℝ) else 0) + (if k = e2 p then 1 else 0))
            (fun k : V => (if k = e1 q then (1 : ℝ) else 0) + (if k = e2 q then 1 else 0))) ∧
      (∀ k : V, ∃ p, e1 p = k ∨ e2 p = k) ∧
      (∀ a b : V, ∃ k, Walk (fun x y : V =>
         ∃ p, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b) := by
  have hlower := affineRootSpanRankAtLeastTwelve u v hnorm hgram hcommon h70
  exact Order12.Deficit19Roots.ADEModel.unsignedEdgeModelOfRank
    u adj hnorm hgram hadj hlower hdim hdeg hcomm4 hconnR

end Order12.Deficit20

