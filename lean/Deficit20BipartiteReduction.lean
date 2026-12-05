/- Adapted from the Apache-2.0 138-line proof, commit 1c0dc481caf15fcb6713e694ecd98154685bf387.
   Reuse of signed hyperplane lemmas, followed by the new 21-coordinate exclusion. -/
open Finset Order12.Deficit19

namespace Order12.Deficit20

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

/-- The remaining extension problem concerns the bipartite coordinate models. -/
theorem extends137OfBipartiteCase {P L : Type} [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L]
    (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (hbip : ∀ (V : Type) [Fintype V] [DecidableEq V] (e1 e2 : BlockRoot B → V),
      Fintype.card V ≤ 20 →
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
  · have hParts (p : BlockRoot B) : col (e1 p) ≠ col (e2 p) :=
      hcol _ _ ⟨p, Or.inl ⟨rfl, rfl⟩⟩
    have hV20 := bipartiteCoordinatesLeTwenty B hp hl hsize hmeet e1 e2 hV hNe hGram hConn col hParts
    exact hbip V e1 e2 hV20 hCount hNe hInj hGram hActive hConn hNo12 ⟨col, hParts⟩

end Order12.Deficit20
