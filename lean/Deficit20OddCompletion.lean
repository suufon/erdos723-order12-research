/- Adapted from the Apache-2.0 138-line proof, commit 1c0dc481caf15fcb6713e694ecd98154685bf387.
   Reuse of odd-walk helpers and axes, with the new 137-line half-integral budget. -/
open Finset Order12.Deficit19

namespace Order12.Deficit20

private lemma bipartite_or_odd_closed_walk {V : Type*} [Fintype V] [DecidableEq V]
    (adjG : V → V → Prop) (hsym : ∀ a b, adjG a b → adjG b a)
    (hconn : ∀ a b : V, ∃ k, Walk adjG k a b) (v0 : V) :
    (∃ m : ℕ, m % 2 = 1 ∧ Walk adjG m v0 v0) ∨
    (∃ col : V → Bool, ∀ a b : V, adjG a b → col a ≠ col b) := by
  classical
  by_cases hodd : ∃ m : ℕ, m % 2 = 1 ∧ Walk adjG m v0 v0
  · exact Or.inl hodd
  · right
    let col : V → Bool := fun x => decide ((hconn v0 x).choose % 2 = 1)
    refine ⟨col, fun a b hab => ?_⟩
    let k1 := (hconn v0 a).choose
    let w1 : Walk adjG k1 v0 a := (hconn v0 a).choose_spec
    let k2 := (hconn v0 b).choose
    let w2 : Walk adjG k2 v0 b := (hconn v0 b).choose_spec
    have hw_closed : Walk adjG (k1 + (k2 + 1)) v0 v0 :=
      w1.append (Walk.cons hab (w2.reverse hsym))
    have heven : (k1 + (k2 + 1)) % 2 ≠ 1 := fun h1 => hodd ⟨k1 + (k2 + 1), h1, hw_closed⟩
    dsimp [col]
    by_cases h1 : k1 % 2 = 1 <;> by_cases h2 : k2 % 2 = 1 <;> simp [h1, h2] <;> omega

private lemma walk_parity_int {V : Type*} (adjG : V → V → Prop) (f : V → ℝ)
    (hstep : ∀ a b : V, adjG a b → ∃ k : ℤ, f a + f b = (k : ℝ))
    {n : ℕ} {a b : V} (w : Walk adjG n a b) :
    ∃ k : ℤ, f b = (if n % 2 = 0 then f a else -f a) + (k : ℝ) := by
  induction w with
  | nil x => exact ⟨0, by simp⟩
  | @cons m x y z hxy _ ih =>
    obtain ⟨k1, hk1⟩ := hstep x y hxy
    obtain ⟨k2, hk2⟩ := ih
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      refine ⟨k1 + k2, ?_⟩
      simp only [hm, ↓reduceIte, hm1] at hk2 ⊢
      push_cast; linarith
    · have hm1 : (m + 1) % 2 = 0 := by omega
      refine ⟨k2 - k1, ?_⟩
      simp only [hm, ↓reduceIte, hm1] at hk2 ⊢
      push_cast; linarith

private lemma walk_parity_zero {V : Type*} (adjG : V → V → Prop) (f : V → ℝ)
    (hstep : ∀ a b : V, adjG a b → f a + f b = 0)
    {n : ℕ} {a b : V} (w : Walk adjG n a b) :
    f b = if n % 2 = 0 then f a else -f a := by
  induction w with
  | nil x => simp
  | @cons m x y z hxy _ ih =>
    have h1 := hstep x y hxy
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, ↓reduceIte, hm1] at ih ⊢; linarith
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, ↓reduceIte, hm1] at ih ⊢; linarith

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

end Order12.Deficit20

open Finset Order12.Deficit19
open scoped Classical

namespace Order12.Deficit20

theorem supportVertexCountLower {R V : Type} [Fintype R] [Fintype V] [DecidableEq V]
    (e1 e2 : R → V) (hNe : ∀ p, e1 p ≠ e2 p)
    (hInj : ∀ p q, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q)
    (hCount : 70 ≤ Fintype.card R) : 13 ≤ Fintype.card V := by
  let S := (univ : Finset V).powersetCard 2
  let pair (p : R) : S := ⟨{e1 p, e2 p}, mem_powersetCard.mpr ⟨subset_univ _, by simp [hNe]⟩⟩
  have hCard := Fintype.card_le_of_injective pair (fun p q h => (hInj p q).mp (congrArg Subtype.val h))
  rw [Fintype.card_coe, show S = univ.powersetCard 2 from rfl, card_powersetCard, card_univ] at hCard
  by_contra! hV
  have hb := Nat.choose_le_choose 2 (show Fintype.card V ≤ 12 by omega)
  have hc : Nat.choose 12 2 = 66 := by decide
  rw [hc] at hb
  omega

/-- An odd closed walk in the coordinate graph forces an extending block. -/
theorem oddModelExtends137 {P L V : Type} [Fintype P] [Fintype L] [Fintype V]
    [DecidableEq P] [DecidableEq L] [DecidableEq V]
    (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (hDef : ∀ p, defic B p = 0 ∨ 2 ≤ defic B p)
    (hMass : ∑ p, defic B p = 260) (hExcess : ∑ p, defic B p * (defic B p - 2) = 120)
    (e1 e2 : BlockRoot B → V) (hCount : 70 ≤ Fintype.card (BlockRoot B))
    (he12_ne : ∀ p, e1 p ≠ e2 p)
    (hInj : ∀ p q, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q)
    (hGram : ∀ p q : BlockRoot B, dot (uVec B p.1) (uVec B q.1) =
        dot (basisV (e1 p) + basisV (e2 p)) (basisV (e1 q) + basisV (e2 q)))
    (hconnG : ∀ a b : V, ∃ k, Walk (fun x y : V =>
      ∃ p, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b)
    (v0 : V) (m_odd : ℕ) (hm_odd : m_odd % 2 = 1)
    (wodd : Walk (fun x y : V => ∃ p, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x))
      m_odd v0 v0) :
    ∃ N : Finset P, N.card = 13 ∧ ∀ l, (N ∩ B l).card = 1 := by
  classical
  let RSub := BlockRoot B
  let uR : RSub → P → ℝ := fun p => uVec B p.1
  let adjG : V → V → Prop := fun x y => ∃ p, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)
  let w : RSub → V → ℝ := fun p => basisV (e1 p) + basisV (e2 p)
  have hgram : ∀ p q, dot (uR p) (uR q) = dot (w p) (w q) := hGram
  let Φ := gramEquiv uR w hgram
  have hspan_w_top : Submodule.span ℝ (Set.range w) = ⊤ :=
    span_w_eq_top_of_odd_walk e1 e2 he12_ne hconnG v0 m_odd hm_odd wodd
  have hspan_uR_le : Submodule.span ℝ (Set.range uR) ≤ LinearMap.range (projLin B) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨T (basisE p.1), rfl⟩
  have hproj_of_mem : ∀ x ∈ LinearMap.range (projLin B), proj B x = x := by
    rintro _ ⟨y, rfl⟩
    exact proj_idem B hp hsize hmeet y
  have hRootDef (p : RSub) : defic B p.1 = 2 :=
    (columnDefect_eq_defic B p.1).symm.trans p.2
  -- Construct orthonormal basis E : V → P → ℝ in range (projLin B).
  let E : V → P → ℝ := fun i => (Φ ⟨basisV i, hspan_w_top ▸ Submodule.mem_top⟩).1
  have hE_mem : ∀ i : V, E i ∈ LinearMap.range (projLin B) := fun i =>
    hspan_uR_le (Φ ⟨basisV i, hspan_w_top ▸ Submodule.mem_top⟩).2
  have hE_proj : ∀ i : V, proj B (E i) = E i := fun i => hproj_of_mem (E i) (hE_mem i)
  have hE_orth : ∀ i j : V, dot (E i) (E j) = if i = j then 1 else 0 := fun i j => by
    dsimp [E]; rw [gramEquiv_dot, dot_basisV_left]; rfl
  have hE_uR : ∀ p : RSub, uR p = E (e1 p) + E (e2 p) := fun p => by
    have h := gramEquiv_apply_gen uR w hgram p
    have hsplit : (⟨w p, Submodule.subset_span ⟨p, rfl⟩⟩ : Submodule.span ℝ (Set.range w)) =
        ⟨basisV (e1 p), hspan_w_top ▸ Submodule.mem_top⟩ +
        ⟨basisV (e2 p), hspan_w_top ▸ Submodule.mem_top⟩ := Subtype.ext rfl
    rw [hsplit, map_add, Submodule.coe_add] at h
    exact h.symm
  -- Prove dot (vVec B) (E i) = 1 for all i : V via the odd closed walk!
  have hE_V : ∀ i : V, dot (vVec B) (E i) = 1 := by
    let f : V → ℝ := fun i => dot (vVec B) (E i) - 1
    have hstep : ∀ a b : V, adjG a b → f a + f b = 0 := by
      rintro a b ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have h2 : dot (vVec B) (uR p) = 2 := by
          rw [dot_comm]; dsimp [uR]; rw [dot_uVec_vVec B hp hsize hmeet p.1, hRootDef p]; norm_num
        rw [hE_uR p, dot_add_right] at h2; dsimp [f]; linarith
      · have h2 : dot (vVec B) (uR p) = 2 := by
          rw [dot_comm]; dsimp [uR]; rw [dot_uVec_vVec B hp hsize hmeet p.1, hRootDef p]; norm_num
        rw [hE_uR p, dot_add_right] at h2; dsimp [f]; linarith
    have hf0 : f v0 = 0 := by
      have h := walk_parity_zero adjG f hstep wodd
      have hm0 : m_odd % 2 ≠ 0 := by omega
      simp only [hm0, ↓reduceIte] at h; linarith
    intro i
    obtain ⟨k, wk⟩ := hconnG v0 i
    have hk := walk_parity_zero adjG f hstep wk
    rw [hf0] at hk
    have hfi : f i = 0 := by split_ifs at hk <;> linarith
    dsimp [f] at hfi; linarith
  -- Coordinates coord q i = dot (uVec B q) (E i).
  let coord : P → V → ℝ := fun q i => dot (uVec B q) (E i)
  have hcoord_sq_sum : ∀ i : V, ∑ q : P, coord q i ^ 2 = 13 := fun i => by
    dsimp [coord]; rw [frame_identity B hp (E i) (hE_proj i), hE_orth i i, if_pos rfl, hE_V i]; norm_num
  have hcoord_block_sum : ∀ (l : L) (i : V), ∑ q ∈ B l, coord q i = 1 := fun l i => by
    dsimp [coord]; rw [← dot_sum_left, sum_uVec_block B hp hsize hmeet l, hE_V i]
  have hcoord_root : ∀ (p : RSub) (i : V), coord p.1 i = (if i = e1 p then 1 else 0) + (if i = e2 p then 1 else 0) :=
    fun p i => by
      dsimp [coord]; change dot (uR p) (E i) = _
      rw [hE_uR p, dot_add_left, hE_orth (e1 p) i, hE_orth (e2 p) i]
      by_cases h1 : i = e1 p <;> by_cases h2 : i = e2 p <;> simp [h1, h2, eq_comm]
  have hcoord_bessel : ∀ q : P, ∑ i : V, coord q i ^ 2 ≤ (defic B q : ℝ) := by
    intro q
    let yperp := uVec B q - ∑ i : V, coord q i • E i
    have hnn := dot_self_nonneg yperp
    have hexp : dot yperp yperp = (defic B q : ℝ) - ∑ i : V, coord q i ^ 2 := by
      dsimp [yperp]
      rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_uVec_self B hp hsize hmeet q,
        dot_sum_left, dot_sum_left, dot_sum_right]
      have hcross : ∑ i : V, dot (coord q i • E i) (uVec B q) = ∑ i : V, coord q i ^ 2 :=
        sum_congr rfl fun i _ => by rw [dot_smul_left, dot_comm]; dsimp [coord]; ring
      have hcross2 : ∑ i : V, dot (uVec B q) (coord q i • E i) = ∑ i : V, coord q i ^ 2 :=
        sum_congr rfl fun i _ => by rw [dot_smul_right]; dsimp [coord]; ring
      have hdiag : ∑ i : V, dot (coord q i • E i) (∑ j : V, coord q j • E j) = ∑ i : V, coord q i ^ 2 := by
        apply sum_congr rfl; intro i _
        rw [dot_sum_right]
        have hterm : ∀ j : V, dot (coord q i • E i) (coord q j • E j) = if j = i then coord q i ^ 2 else 0 := by
          intro j; rw [dot_smul_left, dot_smul_right, hE_orth i j]
          by_cases e : j = i
          · subst e; simp [sq]
          · have e' : i ≠ j := Ne.symm e; simp [e, e']
        simp_rw [hterm]; simp
      rw [hcross, hcross2, hdiag]; ring
    linarith

  -- Every point q : P has either all-integer or all-half-integer coordinates!
  have hcoord_dich : ∀ q : P, (∀ i : V, ∃ k : ℤ, coord q i = (k : ℝ)) ∨
      (∀ i : V, ∃ k : ℤ, coord q i = (k : ℝ) + 1 / 2) := by
    intro q
    have hstep : ∀ a b : V, adjG a b → ∃ k : ℤ, coord q a + coord q b = (k : ℝ) := by
      rintro a b ⟨p, hpe⟩
      have hsum_eq : coord q a + coord q b = dot (uVec B q) (uR p) := by
        dsimp [coord]; rw [← dot_add_right, hE_uR p]
        rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [add_comm]
      rw [hsum_eq]; dsimp [uR]
      by_cases hqp : q = p.1
      · refine ⟨2, ?_⟩; rw [hqp, dot_uVec_self B hp hsize hmeet p.1, hRootDef p]
      · rw [dot_uVec_ne B hp hsize hmeet hqp]
        split_ifs
        · exact ⟨0, by norm_num⟩
        · exact ⟨1, by norm_num⟩
    obtain ⟨k0, hk0⟩ := walk_parity_int adjG (coord q) hstep wodd
    have hm0 : m_odd % 2 ≠ 0 := by omega
    simp only [hm0, ↓reduceIte] at hk0
    by_cases heven : k0 % 2 = 0
    · left; intro i
      obtain ⟨n, wn⟩ := hconnG v0 i
      obtain ⟨ki, hki⟩ := walk_parity_int adjG (coord q) hstep wn
      have hv0_int : coord q v0 = ((k0 / 2 : ℤ) : ℝ) := by
        have h2 : (2 : ℤ) * (k0 / 2) = k0 := by omega
        have h2r : (2 : ℝ) * ((k0 / 2 : ℤ) : ℝ) = (k0 : ℝ) := by exact_mod_cast h2
        linarith
      rw [hv0_int] at hki
      split_ifs at hki
      · exact ⟨k0 / 2 + ki, by push_cast; linarith⟩
      · exact ⟨ki - k0 / 2, by push_cast; linarith⟩
    · right; intro i
      obtain ⟨n, wn⟩ := hconnG v0 i
      obtain ⟨ki, hki⟩ := walk_parity_int adjG (coord q) hstep wn
      have hv0_half : coord q v0 = (((k0 - 1) / 2 : ℤ) : ℝ) + 1 / 2 := by
        have h2 : (2 : ℤ) * ((k0 - 1) / 2) + 1 = k0 := by omega
        have h2r : (2 : ℝ) * (((k0 - 1) / 2 : ℤ) : ℝ) + 1 = (k0 : ℝ) := by exact_mod_cast h2
        linarith
      rw [hv0_half] at hki
      split_ifs at hki
      · exact ⟨(k0 - 1) / 2 + ki, by push_cast; linarith⟩
      · exact ⟨ki - (k0 - 1) / 2 - 1, by push_cast; linarith⟩

  have hRootEnergy (q : P) (hq : defic B q = 2) : ∑ i, coord q i ^ 2 = 2 := by
    let p : RSub := ⟨q, (columnDefect_eq_defic B q).trans hq⟩
    have hterm (i : V) : coord q i ^ 2 =
        (if i = e1 p then (1 : ℝ) else 0) + (if i = e2 p then 1 else 0) := by
      change coord p.1 i ^ 2 = _
      rw [hcoord_root]
      by_cases h1 : i = e1 p
      · subst i; simp [he12_ne p]
      · by_cases h2 : i = e2 p
        · subst i; simp [(he12_ne p).symm]
        · simp [h1, h2]
    rw [sum_congr rfl (fun i _ => hterm i), sum_add_distrib, sum_ite_eq', sum_ite_eq',
      if_pos (mem_univ _), if_pos (mem_univ _)] <;> norm_num
  have hInt := integralCoordinatesOfFrame137 B coord hmeet hDef hMass hExcess
    (supportVertexCountLower e1 e2 he12_ne hInj hCount) hcoord_bessel hcoord_sq_sum
    hcoord_block_sum hRootEnergy hcoord_dich
  choose c hc using fun p : P => hInt p v0
  exact extendingBlockOfIntegralAxis B hp hsize hmeet (E v0) (hE_proj v0)
    (by rw [hE_orth, if_pos rfl]) (hE_V v0) c (fun p => (hc p).symm)



/-- The remaining extension problem concerns the bipartite coordinate models. -/
theorem extends137OfBipartiteCase {P L : Type} [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L]
    (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (hbip : ∀ (V : Type) [Fintype V] [DecidableEq V] (e1 e2 : BlockRoot B → V),
      Fintype.card V ≤ 21 →
      70 ≤ Fintype.card (BlockRoot B) →
      (∀ p, e1 p ≠ e2 p) →
      (∀ p q, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q) →
      (∀ p q : BlockRoot B, dot (uVec B p.1) (uVec B q.1) =
        dot (basisV (e1 p) + basisV (e2 p)) (basisV (e1 q) + basisV (e2 q))) →
      (∀ k : V, ∃ p, e1 p = k ∨ e2 p = k) →
      (∀ a b : V, ∃ k, Walk (fun x y : V =>
          ∃ p, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b) →
      (∀ p, deg B p ≠ 12) →
      (∃ col : V → Bool, ∀ p : BlockRoot B, col (e1 p) ≠ col (e2 p)) →
      ∃ N : Finset P, N.card = 13 ∧ ∀ l, (N ∩ B l).card = 1) :
    ∃ N : Finset P, N.card = 13 ∧ ∀ l, (N ∩ B l).card = 1 := by
  classical
  by_cases h12 : ∃ p, deg B p = 12
  · obtain ⟨p, hp12⟩ := h12
    obtain ⟨N, hN, _, hInter⟩ := extend_at_degree_twelve B hp hsize hmeet p hp12
    exact ⟨N, hN, hInter⟩
  rcases extendAtPencilOrClassify137 B hp hl hsize hmeet with h | ⟨V, iV, iDecV, e1, e2,
    hV, hCount, hNe, hInj, hGramRaw, hActive, hConn⟩
  · exact h
  let adjG : V → V → Prop := fun a b =>
    ∃ p : BlockRoot B, (e1 p = a ∧ e2 p = b) ∨ (e1 p = b ∧ e2 p = a)
  have hSym (a b : V) (h : adjG a b) : adjG b a := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp.symm⟩
  have hGram (p q : BlockRoot B) : dot (uVec B p.1) (uVec B q.1) =
      dot (basisV (e1 p) + basisV (e2 p)) (basisV (e1 q) + basisV (e2 q)) :=
    hGramRaw p q
  obtain ⟨p₀⟩ : Nonempty (BlockRoot B) := Fintype.card_pos_iff.mp (by omega)
  have hNo12 (p : P) : deg B p ≠ 12 := fun he => h12 ⟨p, he⟩
  rcases bipartite_or_odd_closed_walk adjG hSym hConn (e1 p₀) with ⟨m, hm, hw⟩ | ⟨col, hcol⟩
  · have hDef (p : P) : defic B p = 0 ∨ 2 ≤ defic B p := by
      have hu := deg_le_13 B hp hsize hmeet p
      have hne := hNo12 p
      unfold defic
      omega
    obtain ⟨_, _, _, _, _, hm260, he120⟩ := residualIdentities (incidenceMatrix B)
      hp hl (incidenceRows B hsize) (incidenceGram B hsize hmeet)
    have hMass : ∑ p, defic B p = 260 := by simpa only [columnDefect_eq_defic] using hm260
    have hExcess : ∑ p, defic B p * (defic B p - 2) = 120 := by
      simpa only [columnDefect_eq_defic] using he120
    exact oddModelExtends137 B hp hsize hmeet hDef hMass hExcess e1 e2 hCount hNe hInj
      hGram hConn (e1 p₀) m hm hw
  · exact hbip V e1 e2 hV hCount hNe hInj hGram hActive hConn hNo12
      ⟨col, fun p => hcol _ _ ⟨p, Or.inl ⟨rfl, rfl⟩⟩⟩

end Order12.Deficit20
