/- Assemble with the verified frame, incidence and connectivity modules. See the proof notes. -/
open Finset Order12.Deficit19
open scoped BigOperators Matrix Classical

namespace Order12.Deficit20

/-- The points of a partial plane with exactly two uncovered lines through them. -/
abbrev BlockRoot {P L : Type} [Fintype L] [DecidableEq P] (B : L → Finset P) :=
  {p : P // columnDefect (incidenceMatrix B) p = 2}

private theorem columnDefect_eq_defic {P L : Type} [Fintype L] [DecidableEq P]
    (B : L → Finset P) (p : P) :
    columnDefect (incidenceMatrix B) p = defic B p := by
  change 13 - (∑ l, (if p ∈ B l then (1 : ℤ) else 0) * 1) = 13 - _
  simp [deg]

private theorem incidenceDot_eq_residual {P L : Type} [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L]
    (B : L → Finset P) (hp : Fintype.card P = 157)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) (p q : P) :
    dot (uVec B p) (uVec B q) = (residualMatrix (incidenceMatrix B) p q : ℝ) := by
  have hpair : ((incidenceMatrix B)ᵀ * incidenceMatrix B) p q =
      ((univ.filter (fun l => p ∈ B l ∧ q ∈ B l)).card : ℤ) := by
    calc
      _ = ∑ l, if p ∈ B l ∧ q ∈ B l then (1 : ℤ) else 0 := by
        apply sum_congr rfl
        intro l _
        by_cases hp' : p ∈ B l <;> by_cases hq' : q ∈ B l <;>
          simp [incidenceMatrix, hp', hq']
      _ = _ := Finset.sum_boole _ _
  rw [dot_uVec B hp hsize hmeet]
  change _ = (((12 : Matrix P P ℤ) p q + 1 -
    ((incidenceMatrix B)ᵀ * incidenceMatrix B) p q : ℤ) : ℝ)
  rw [hpair]
  by_cases he : p = q <;> simp [he, Matrix.ofNat_apply]

private theorem walkOfSimpleGraphWalk {R : Type} {A : SimpleGraph R} {p q : R}
    (w : A.Walk p q) : ∃ k, Walk A.Adj k p q := by
  induction w with
  | nil => exact ⟨0, .nil _⟩
  | cons h _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .cons h hk⟩

private theorem mapRootNeighbors {P : Type} [Fintype P] [DecidableEq P]
    (G : Matrix P P ℤ) (d : P → ℤ) (hSym : Gᵀ = G) (p : {p : P // d p = 2}) :
    ((univ.filter ((residualRootGraph G d hSym).Adj p)).map
      ⟨Subtype.val, Subtype.val_injective⟩) = rootNeighbors G d p.1 := by
  ext q
  constructor
  · intro hq
    obtain ⟨r, hr, rfl⟩ := mem_map.mp hq
    obtain ⟨hne, he⟩ := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_univ _, fun e => hne (Subtype.ext e.symm), r.2, he⟩
  · intro hq
    obtain ⟨hne, hroot, he⟩ := (mem_filter.mp hq).2
    exact mem_map.mpr ⟨⟨q, hroot⟩, mem_filter.mpr
      ⟨mem_univ _, fun e => hne (congrArg Subtype.val e.symm), he⟩, rfl⟩

/-- Either the degree-12 pencil gives the new line directly, or the roots of the
137-line configuration have the connected unsigned-edge coordinate model. -/
theorem extendAtPencilOrClassify137 {P L : Type} [Fintype P] [Fintype L]
    [DecidableEq P] [DecidableEq L]
    (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1) :
    (∃ N : Finset P, N.card = 13 ∧ ∀ l, (N ∩ B l).card = 1) ∨
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (e1 e2 : BlockRoot B → V),
      Fintype.card V ≤ 21 ∧
      70 ≤ Fintype.card (BlockRoot B) ∧
      (∀ p, e1 p ≠ e2 p) ∧
      (∀ p q, ({e1 p, e2 p} : Finset V) = {e1 q, e2 q} ↔ p = q) ∧
      (∀ p q : BlockRoot B, dot (uVec B p.1) (uVec B q.1) =
        dot (fun k : V => (if k = e1 p then (1 : ℝ) else 0) + (if k = e2 p then 1 else 0))
            (fun k : V => (if k = e1 q then (1 : ℝ) else 0) + (if k = e2 q then 1 else 0))) ∧
      (∀ k : V, ∃ p, e1 p = k ∨ e2 p = k) ∧
      (∀ a b : V, ∃ k, Walk (fun x y : V =>
         ∃ p, (e1 p = x ∧ e2 p = y) ∨ (e1 p = y ∧ e2 p = x)) k a b) := by
  classical
  by_cases h12 : ∃ p, deg B p = 12
  · obtain ⟨p, hp12⟩ := h12
    obtain ⟨N, hNcard, _, hNmeet⟩ := extend_at_degree_twelve B hp hsize hmeet p hp12
    exact Or.inl ⟨N, hNcard, hNmeet⟩
  right
  let M := incidenceMatrix B
  let G := residualMatrix M
  let d := columnDefect M
  let R := BlockRoot B
  obtain ⟨hSym, hGram, hOnes, _, hWeighted, hMass, hExcess⟩ :=
    residualIdentities M hp hl (incidenceRows B hsize) (incidenceGram B hsize hmeet)
  change Gᵀ = G at hSym
  change G * G = 12 * G + Matrix.vecMulVec d d at hGram
  obtain ⟨hDiag, hOff⟩ := residualEntries B hmeet
  change ∀ p, G p p = d p at hDiag
  change ∀ p q, p ≠ q → G p q = 0 ∨ G p q = 1 at hOff
  have hd (p : P) : d p = defic B p := columnDefect_eq_defic B p
  have hDef (p : P) : d p = 0 ∨ 2 ≤ d p := by
    have hUpper := deg_le_13 B hp hsize hmeet p
    have hNoTwelve : deg B p ≠ 12 := fun he => h12 ⟨p, he⟩
    rw [hd, defic]
    omega
  have hRow (p : P) : ∑ q, G p q = 13 * d p := by
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul, G, d] using congrFun hOnes p
  have hWeight (p : P) : ∑ q, G p q * d q = 32 * d p := by
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul, G, d] using congrFun hWeighted p
  let A := residualRootGraph G d hSym
  let u : R → P → ℝ := fun p => uVec B p.1
  have hDot (p q : R) : dot (u p) (u q) = (G p.1 q.1 : ℝ) :=
    incidenceDot_eq_residual B hp hsize hmeet p.1 q.1
  have hRoot (p : R) : d p.1 = 2 := p.2
  have hNorm (p : R) : dot (u p) (u p) = 2 := by
    rw [hDot, hDiag, hRoot p] <;> norm_num
  have hOffReal (p q : R) (hne : p ≠ q) : dot (u p) (u q) = 0 ∨ dot (u p) (u q) = 1 := by
    rw [hDot]
    rcases hOff p.1 q.1 (fun e => hne (Subtype.ext e)) with h | h <;> simp [h]
  have hCommon (p : R) : dot (vVec B) (u p) = 2 := by
    rw [dot_comm, show u p = uVec B p.1 from rfl, dot_uVec_vVec B hp hsize hmeet, ← hd, hRoot p] <;> norm_num
  have hAdj (p q : R) : A.Adj p q ↔ p ≠ q ∧ dot (u p) (u q) = 1 := by
    rw [hDot]
    change (p ≠ q ∧ G p.1 q.1 = 1) ↔ p ≠ q ∧ (G p.1 q.1 : ℝ) = 1
    norm_cast
  have hCount : 70 ≤ Fintype.card R := by
    simpa [R, BlockRoot, d, M, Fintype.card_subtype] using rootsAtLeastSeventy d hDef hMass hExcess
  have hSpan : Submodule.span ℝ (Set.range u) ≤ LinearMap.range (projLin B) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨T (basisE p.1), rfl⟩
  have hDim := Submodule.finrank_mono hSpan
  rw [finrank_range_projLin_137 B hp hl hsize hmeet] at hDim
  have hDegree (p : R) : 5 ≤ (univ.filter (A.Adj p)).card := by
    have h := rootNeighborCountLower G d hSym hDiag hOff hDef hRow hWeight p.2
    rw [← mapRootNeighbors G d hSym, card_map] at h
    change 5 ≤ (univ.filter ((residualRootGraph G d hSym).Adj p)).card
    exact le_trans (by decide : 5 ≤ 12) h
  have hComm (p q : R) (hne : p ≠ q) (hn : ¬ A.Adj p q) :
      (univ.filter (A.Adj p) ∩ univ.filter (A.Adj q)).card ≤ 4 := by
    have h0 : G p.1 q.1 = 0 := by
      rcases hOff p.1 q.1 (fun e => hne (Subtype.ext e)) with h | h
      · exact h
      · exact False.elim (hn ⟨hne, h⟩)
    have h := rootCommonNeighborsAtMostFour G d hSym hGram hDiag hOff hDef p.2 q.2 h0
    rw [← mapRootNeighbors G d hSym p, ← mapRootNeighbors G d hSym q,
      ← Finset.map_inter, Finset.card_map] at h
    exact h
  have hConnect (p q : R) : ∃ k, Walk A.Adj k p q := by
    have h := residualRootsPreconnected G d hSym hGram hDiag hOff hDef hRow hWeight hMass hExcess
    obtain ⟨w⟩ := h p q
    exact walkOfSimpleGraphWalk w
  obtain ⟨V, instV, instDecV, e1, e2, hV, hNe, hInj, hU, hActive, hWalk⟩ :=
    rootUnsignedCoordinates u (vVec B) A.Adj hNorm hOffReal hCommon hAdj
      hCount hDim hDegree hComm hConnect
  exact ⟨V, instV, instDecV, e1, e2, hV, hCount, hNe, hInj, hU, hActive, hWalk⟩

end Order12.Deficit20
