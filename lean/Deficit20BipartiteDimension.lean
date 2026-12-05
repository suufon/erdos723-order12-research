/- Adapted from the Apache-2.0 138-line proof, commit 1c0dc481caf15fcb6713e694ecd98154685bf387.
   Reuse of signed hyperplane lemmas, followed by the new 21-coordinate exclusion. -/
open Finset Order12.Deficit19

namespace Order12.Deficit20

private lemma walk_col_parity {V : Type*} (adjG : V → V → Prop) (col : V → Bool)
    (hcol : ∀ a b : V, adjG a b → col a ≠ col b)
    {n : ℕ} {a b : V} (w : Walk adjG n a b) :
    col b = if n % 2 = 0 then col a else !col a := by
  induction w with
  | nil x => simp
  | @cons m x y z hxy _ ih =>
    have h1 : col y = !col x := by
      have hne := hcol x y hxy
      cases hx : col x <;> cases hy : col y <;> simp_all
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte, hm1] at ih ⊢; rw [ih, h1]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte, hm1] at ih ⊢; rw [ih, h1, Bool.not_not]

private def basisV {V : Type*} [DecidableEq V] (a b : V) : ℝ := if b = a then 1 else 0

private lemma dot_basisV_left {V : Type*} [Fintype V] [DecidableEq V] (a : V) (y : V → ℝ) :
    dot (basisV a) y = y a := by
  unfold basisV; exact dot_basis_left a y

private lemma basisV_diff_mem_span {V R : Type*} [Fintype V] [DecidableEq V]
    (e1 e2 : R → V) (he12 : ∀ p, e1 p ≠ e2 p)
    {n : ℕ} {a b : V}
    (w : Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) n a b) :
    basisV a - (if n % 2 = 0 then (1 : ℝ) else -1) • basisV b ∈
      Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) := by
  induction w with
  | nil x => simp
  | @cons m x y z hxy _ ih =>
    obtain ⟨p, hp⟩ := hxy
    have hw_xy : basisV x + basisV y ∈
        Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Submodule.subset_span ⟨p, rfl⟩
      · rw [add_comm]; exact Submodule.subset_span ⟨p, rfl⟩
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte, hm1, one_smul, neg_smul, sub_neg_eq_add] at ih ⊢
      have heq : basisV x + basisV z = (basisV x + basisV y) - (basisV y - basisV z) := by abel
      rw [heq]; exact Submodule.sub_mem _ hw_xy ih
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte, hm1, one_smul, neg_smul, sub_neg_eq_add] at ih ⊢
      have heq : basisV x - basisV z = (basisV x + basisV y) - (basisV y + basisV z) := by abel
      rw [heq]; exact Submodule.sub_mem _ hw_xy ih

private lemma span_w_eq_top_of_odd_walk {V R : Type*} [Fintype V] [DecidableEq V]
    (e1 e2 : R → V) (he12 : ∀ p, e1 p ≠ e2 p)
    (hconn : ∀ a b : V, ∃ k, Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b)
    (v0 : V) (m : ℕ) (hm : m % 2 = 1)
    (wodd : Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) m v0 v0) :
    Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) = ⊤ := by
  set S := Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p))
  have hv0 : basisV v0 ∈ S := by
    have h := basisV_diff_mem_span e1 e2 he12 wodd
    have hm0 : m % 2 ≠ 0 := by omega
    simp only [hm0, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add] at h
    have h2 : basisV v0 = (1 / 2 : ℝ) • (basisV v0 + basisV v0) := by
      ext x; simp [Pi.add_apply]; ring
    rw [h2]; exact Submodule.smul_mem S _ h
  have hbasis : ∀ x : V, basisV x ∈ S := by
    intro x
    obtain ⟨k, wk⟩ := hconn v0 x
    have hk := basisV_diff_mem_span e1 e2 he12 wk
    by_cases hke : k % 2 = 0
    · simp only [hke, ↓reduceIte, one_smul] at hk
      have heq : basisV x = basisV v0 - (basisV v0 - basisV x) := by abel
      rw [heq]; exact Submodule.sub_mem S hv0 hk
    · simp only [hke, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add] at hk
      have heq : basisV x = (basisV v0 + basisV x) - basisV v0 := by abel
      rw [heq]; exact Submodule.sub_mem S hk hv0
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ x : V, f x • basisV x := by
    ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisV]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [Ne.symm hxy]
    · intro h; exact absurd (mem_univ y) h
  rw [hf]
  exact Submodule.sum_mem S fun x _ => Submodule.smul_mem S (f x) (hbasis x)

private lemma span_w_eq_ker_of_bipartite {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V]
    (e1 e2 : R → V) (he12 : ∀ p, e1 p ≠ e2 p)
    (hconn : ∀ a b : V, ∃ k, Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b)
    (col : V → Bool)
    (hcol : ∀ a b : V, (∃ p : R, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)) → col a ≠ col b)
    (v0 : V) :
    let s : V → ℝ := fun x => if col x = false then 1 else -1
    ∀ f : V → ℝ, f ∈ Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) ↔ dot f s = 0 := by
  intro s f
  set S := Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p))
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
    rw [← hc, dot_sum_left]
    apply sum_eq_zero; intro p _
    rw [dot_smul_left, dot_add_left, dot_basisV_left, dot_basisV_left]
    have hne : col (e1 p) ≠ col (e2 p) := hcol (e1 p) (e2 p) ⟨p, Or.inl ⟨rfl, rfl⟩⟩
    have h0 : s (e1 p) + s (e2 p) = 0 := by
      dsimp [s]; cases h1 : col (e1 p) <;> cases h2 : col (e2 p) <;> simp_all
    rw [h0, mul_zero]
  · intro hfs
    have hs_sq : ∀ x : V, s x * s x = 1 := fun x => by dsimp [s]; cases col x <;> norm_num
    have hdiff : ∀ x : V, s v0 • basisV v0 - s x • basisV x ∈ S := by
      intro x
      obtain ⟨k, wk⟩ := hconn v0 x
      have hk := basisV_diff_mem_span e1 e2 he12 wk
      have hcp := walk_col_parity _ col hcol wk
      have hsign : (if k % 2 = 0 then (1 : ℝ) else -1) = s v0 * s x := by
        dsimp [s]; rw [hcp]
        by_cases hke : k % 2 = 0 <;> simp only [hke, ↓reduceIte] <;> cases col v0 <;> norm_num
      rw [hsign] at hk
      have heq : s v0 • basisV v0 - s x • basisV x = s v0 • (basisV v0 - (s v0 * s x) • basisV x) := by
        rw [smul_sub, smul_smul, show s v0 * (s v0 * s x) = (s v0 * s v0) * s x by ring, hs_sq v0, one_mul]
      rw [heq]; exact Submodule.smul_mem S (s v0) hk
    have hf : f = -(∑ x : V, (f x * s x) • (s v0 • basisV v0 - s x • basisV x)) := by
      ext y
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, basisV]
      have hsplit : ∑ x : V, f x * s x * (s v0 * (if y = v0 then 1 else 0) - s x * (if y = x then 1 else 0)) =
          (∑ x : V, f x * s x) * (s v0 * (if y = v0 then 1 else 0)) -
          ∑ x : V, f x * (s x * s x) * (if y = x then 1 else 0) := by
        rw [sum_mul, ← sum_sub_distrib]; apply sum_congr rfl; intro x _; ring
      rw [hsplit]
      have h1 : ∑ x : V, f x * s x = 0 := hfs
      rw [h1, zero_mul, zero_sub, neg_neg]
      rw [Finset.sum_eq_single y]
      · simp [hs_sq y]
      · intro x _ hxy; simp [Ne.symm hxy]
      · intro h; exact absurd (mem_univ y) h
    rw [hf]
    exact Submodule.neg_mem S (Submodule.sum_mem S fun x _ => Submodule.smul_mem S _ (hdiff x))

private lemma finrank_span_w_bipartite {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V]
    (e1 e2 : R → V) (he12 : ∀ p, e1 p ≠ e2 p)
    (hconn : ∀ a b : V, ∃ k, Walk (fun x y : V => ∃ p : R, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b)
    (col : V → Bool)
    (hcol : ∀ a b : V, (∃ p : R, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)) → col a ≠ col b)
    (v0 : V) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p))) + 1 =
      Fintype.card V := by
  let s : V → ℝ := fun x => if col x = false then 1 else -1
  let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => dot f s
      map_add' := fun x y => dot_add_left x y s
      map_smul' := fun c x => dot_smul_left c x s }
  have hker : Submodule.span ℝ (Set.range fun p : R => basisV (e1 p) + basisV (e2 p)) = LinearMap.ker φ := by
    ext f; exact span_w_eq_ker_of_bipartite e1 e2 he12 hconn col hcol v0 f
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]; intro r _
    refine ⟨(r * s v0) • basisV v0, ?_⟩
    dsimp [φ]; rw [dot_smul_left, dot_basisV_left]
    have hsq : s v0 * s v0 = 1 := by dsimp [s]; cases col v0 <;> norm_num
    linear_combination r * hsq
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top, Module.finrank_self, ← hker, Module.finrank_pi] at hrank
  omega


/-- With 21 coordinates, a bipartite edge span has dimension 20 and would
force the square of an integer (the signed color count) to be 21. -/
theorem bipartiteCoordinatesLeTwenty {P L V : Type}
    [Fintype P] [Fintype L] [Fintype V]
    [DecidableEq P] [DecidableEq L] [DecidableEq V]
    (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (e1 e2 : BlockRoot B → V) (hV : Fintype.card V ≤ 21)
    (hNe : ∀ p, e1 p ≠ e2 p)
    (hGram : ∀ p q : BlockRoot B, dot (uVec B p.1) (uVec B q.1) =
        dot (basisV (e1 p) + basisV (e2 p)) (basisV (e1 q) + basisV (e2 q)))
    (hConn : ∀ a b : V, ∃ k, Walk (fun x y : V =>
      ∃ p, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b)
    (col : V → Bool) (hColor : ∀ p, col (e1 p) ≠ col (e2 p)) :
    Fintype.card V ≤ 20 := by
  classical
  by_contra! h
  have hm : Fintype.card V = 21 := by omega
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let R := BlockRoot B
  let u : R → P → ℝ := fun p => uVec B p.1
  let w : R → V → ℝ := fun p => basisV (e1 p) + basisV (e2 p)
  let W := Submodule.span ℝ (Set.range w)
  let U := Submodule.span ℝ (Set.range u)
  let Φ : W ≃ₗ[ℝ] U := gramEquiv u w hGram
  let s : V → ℝ := fun i => if col i = false then 1 else -1
  have hColorEdges (a b : V)
      (he : ∃ p, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)) : col a ≠ col b := by
    obtain ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
    · exact hColor p
    · exact (hColor p).symm
  have hW : ∀ f : V → ℝ, f ∈ W ↔ dot f s = 0 :=
    span_w_eq_ker_of_bipartite e1 e2 hNe hConn col hColorEdges v₀
  have hRankW : Module.finrank ℝ W = 20 := by
    have hh := finrank_span_w_bipartite e1 e2 hNe hConn col hColorEdges v₀
    change Module.finrank ℝ W + 1 = Fintype.card V at hh
    omega
  have hRange : U = LinearMap.range (projLin B) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [show U = Submodule.span ℝ (Set.range u) from rfl, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨T (basisE p.1), rfl⟩
    · rw [← LinearEquiv.finrank_eq Φ, hRankW, finrank_range_projLin_137 B hp hl hsize hmeet]
  have hvU : vVec B ∈ U := by
    rw [hRange]
    exact ⟨fun _ => 1, rfl⟩
  let z : W := Φ.symm ⟨vVec B, hvU⟩
  have hz : (Φ z).1 = vVec B := by simp [z]
  have hzNorm : dot z.1 z.1 = 20 := by
    have hh := gramEquiv_dot u w hGram z z
    change dot (Φ z).1 (Φ z).1 = dot z.1 z.1 at hh
    rw [hz, dot_vVec_self_137 B hp hl hsize hmeet] at hh
    exact hh.symm
  let one : V → ℝ := fun _ => 1
  let t : ℝ := dot one s / 21
  let y := one - t • s
  have hs2 : dot s s = 21 := by
    have hTerm (i : V) : s i * s i = 1 := by dsimp [s]; cases col i <;> norm_num
    simp [dot, hTerm, hm]
  have hone2 : dot one one = 21 := by simp [dot, one, hm]
  have hyW : y ∈ W := by
    rw [hW]
    change dot (one - t • s) s = 0
    rw [dot_sub_left, dot_smul_left, hs2]
    dsimp [t]
    ring
  have hEdge (p : R) : dot (w p) s = 0 := (hW (w p)).mp (Submodule.subset_span ⟨p, rfl⟩)
  have hZEdge (p : R) : dot (w p) z.1 = 2 := by
    let wp : W := ⟨w p, Submodule.subset_span ⟨p, rfl⟩⟩
    have hh := gramEquiv_dot u w hGram wp z
    change dot (Φ wp).1 (Φ z).1 = dot (w p) z.1 at hh
    rw [hz] at hh
    have hwp : (Φ wp).1 = u p := gramEquiv_apply_gen u w hGram p
    rw [hwp] at hh
    have hDef : defic B p.1 = 2 := (columnDefect_eq_defic B p.1).symm.trans p.2
    rw [← hh]
    change dot (uVec B p.1) (vVec B) = 2
    rw [dot_uVec_vVec B hp hsize hmeet, hDef] <;> norm_num
  have hYEdge (p : R) : dot (w p) y = 2 := by
    change dot (w p) (one - t • s) = 2
    rw [dot_sub_right, dot_smul_right, hEdge p, mul_zero, sub_zero]
    norm_num [w, dot_add_left, dot_basisV_left, one]
  have hDiff : z.1 - y ∈ W := Submodule.sub_mem _ z.2 hyW
  have hZero : dot (z.1 - y) (z.1 - y) = 0 := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hDiff
    calc
      _ = dot (∑ p, c p • w p) (z.1 - y) := by rw [hc]
      _ = 0 := by
        rw [dot_sum_left]
        apply sum_eq_zero
        intro p _
        rw [dot_smul_left, dot_sub_right, hZEdge p, hYEdge p, sub_self, mul_zero]
  have hzY : z.1 = y := sub_eq_zero.mp (dot_self_eq_zero.mp hZero)
  have hyN : dot y y = 20 := hzY ▸ hzNorm
  change dot (one - t • s) (one - t • s) = 20 at hyN
  simp only [dot_sub_left, dot_sub_right, dot_smul_right, dot_smul_left,
    hs2, hone2, dot_comm s one] at hyN
  have hSquare : dot one s ^ 2 = 21 := by
    dsimp [t] at hyN
    nlinarith only [hyN]
  let k : ℤ := ∑ i : V, if col i = false then 1 else -1
  have hk : (k : ℝ) = dot one s := by
    simp only [k, dot, one, s, Int.cast_sum, one_mul]
    apply sum_congr rfl
    intro i _
    cases col i <;> norm_num
  have hSquareZ : k ^ 2 = 21 := by
    rw [← hk] at hSquare
    exact_mod_cast hSquare
  have hLower : -4 ≤ k := by
    by_contra! hlt
    have hm := mul_nonneg (show 0 ≤ -k - 5 by omega) (show 0 ≤ -k + 5 by omega)
    nlinarith only [hSquareZ, hm]
  have hUpper : k ≤ 4 := by
    by_contra! hgt
    have hm := mul_nonneg (show 0 ≤ k - 5 by omega) (show 0 ≤ k + 5 by omega)
    nlinarith only [hSquareZ, hm]
  have hm := mul_nonneg (show 0 ≤ k + 4 by omega) (show 0 ≤ 4 - k by omega)
  nlinarith only [hSquareZ, hm]

end Order12.Deficit20
