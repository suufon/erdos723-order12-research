
open Finset Order12.Deficit19

namespace Order12.Deficit20

private theorem euclideanInner_eq_dot {K : Type} [Fintype K]
    (x y : EuclideanSpace ℝ K) : inner ℝ x y = dot x.ofLp y.ofLp := by
  simp [PiLp.inner_apply, dot, mul_comm]

/-- Pad the root model to twenty coordinates, sending its all-ones vector to
the distinguished vector at the same time as sending each edge to its root. -/
theorem normalizedAxesOfModel137 {P L V : Type} [Fintype P] [Fintype L] [Fintype V]
    [DecidableEq P] [DecidableEq L] [DecidableEq V]
    (B : L → Finset P) (hp : Fintype.card P = 157) (hl : Fintype.card L = 137)
    (hsize : ∀ l, (B l).card = 13) (hmeet : ∀ l m, l ≠ m → (B l ∩ B m).card = 1)
    (j : V ↪ Fin 20) (e1 e2 : BlockRoot B → V)
    (hGram : ∀ p q : BlockRoot B, dot (uVec B p.1) (uVec B q.1) =
        dot (basisE (e1 p) + basisE (e2 p)) (basisE (e1 q) + basisE (e2 q))) :
    ∃ E : Fin 20 → P → ℝ,
      (∀ i, proj B (E i) = E i) ∧
      (∀ i k, dot (E i) (E k) = if i = k then 1 else 0) ∧
      (∀ i, dot (vVec B) (E i) = 1) ∧
      (∀ p : BlockRoot B, uVec B p.1 = E (j (e1 p)) + E (j (e2 p))) ∧
      (∀ p : P, (∑ i : Fin 20, dot (uVec B p) (E i)) = (defic B p : ℝ)) ∧
      (∀ p q : P, dot (uVec B p) (uVec B q) =
        ∑ i : Fin 20, dot (uVec B p) (E i) * dot (uVec B q) (E i)) := by
  classical
  let W := LinearMap.range (projLin B)
  let onto : (P → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ P := (WithLp.linearEquiv 2 ℝ (P → ℝ)).symm
  let U := W.map onto.toLinearMap
  let X := EuclideanSpace ℝ (Fin 20)
  let c (i : Fin 20) : X := WithLp.toLp 2 (basisE i)
  let one : X := WithLp.toLp 2 (fun _ : Fin 20 => (1 : ℝ))
  let lift (x : P → ℝ) (hx : x ∈ W) : U := ⟨onto x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩⟩
  let model : Option (BlockRoot B) → X := fun p => match p with
    | none => one
    | some r => c (j (e1 r)) + c (j (e2 r))
  let real : Option (BlockRoot B) → U := fun p => match p with
    | none => lift (vVec B) ⟨fun _ => 1, rfl⟩
    | some r => lift (uVec B r.1) ⟨T (basisE r.1), rfl⟩
  have hDimU : Module.finrank ℝ U = 20 := by
    change Module.finrank ℝ (W.map onto.toLinearMap) = 20
    rw [LinearEquiv.finrank_map_eq, finrank_range_projLin_137 B hp hl hsize hmeet]
  have hDimX : Module.finrank ℝ X = 20 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 20)) = 20
    rw [← LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Fin 20 → ℝ)).symm]
    simp
  have hDotBasis {K : Type} [Fintype K] [DecidableEq K] (i k : K) :
      dot (basisE i) (basisE k) = if i = k then 1 else 0 := by
    exact dot_basis_left i (basisE k)
  have hC (i : Fin 20) : (c i).ofLp = basisE i := rfl
  have hOne (i : Fin 20) : dot one.ofLp (c i).ofLp = 1 := by
    rw [hC, dot_comm]
    exact dot_basis_left i (fun _ => 1)
  have hxGram (p q : Option (BlockRoot B)) : inner ℝ (model p) (model q) =
      inner ℝ (real p) (real q) := by
    cases p with
    | none =>
      cases q with
      | none =>
        change inner ℝ one one = inner ℝ (onto (vVec B)) (onto (vVec B))
        rw [euclideanInner_eq_dot, euclideanInner_eq_dot]
        change dot (fun _ : Fin 20 => 1) (fun _ : Fin 20 => 1) = dot (vVec B) (vVec B)
        rw [dot_vVec_self_137 B hp hl hsize hmeet]
        norm_num [dot]
      | some q =>
        change inner ℝ one (c (j (e1 q)) + c (j (e2 q))) =
          inner ℝ (onto (vVec B)) (onto (uVec B q.1))
        rw [inner_add_right, euclideanInner_eq_dot, euclideanInner_eq_dot, euclideanInner_eq_dot, hOne, hOne]
        change (1 : ℝ) + 1 = dot (vVec B) (uVec B q.1)
        have hDef := (columnDefect_eq_defic B q.1).symm.trans q.2
        rw [dot_comm, dot_uVec_vVec B hp hsize hmeet, hDef] <;> norm_num
    | some p =>
      cases q with
      | none =>
        rw [real_inner_comm (model none) (model (some p)), real_inner_comm (real none) (real (some p))]
        have hDef := (columnDefect_eq_defic B p.1).symm.trans p.2
        change inner ℝ one (c (j (e1 p)) + c (j (e2 p))) =
          inner ℝ (onto (vVec B)) (onto (uVec B p.1))
        rw [inner_add_right, euclideanInner_eq_dot, euclideanInner_eq_dot, euclideanInner_eq_dot, hOne, hOne]
        change (1 : ℝ) + 1 = dot (vVec B) (uVec B p.1)
        rw [dot_comm, dot_uVec_vVec B hp hsize hmeet, hDef] <;> norm_num
      | some q =>
        change inner ℝ (c (j (e1 p)) + c (j (e2 p))) (c (j (e1 q)) + c (j (e2 q))) =
          inner ℝ (onto (uVec B p.1)) (onto (uVec B q.1))
        rw [euclideanInner_eq_dot, euclideanInner_eq_dot]
        change dot ((c (j (e1 p))).ofLp + (c (j (e2 p))).ofLp)
            ((c (j (e1 q))).ofLp + (c (j (e2 q))).ofLp) = dot (uVec B p.1) (uVec B q.1)
        simp_rw [hC, hGram p q, dot_add_left, dot_add_right, hDotBasis, j.injective.eq_iff]
  obtain ⟨f, hf⟩ := isometryEquivOfEqualGram model real (hDimX.trans hDimU.symm) hxGram
  let E (i : Fin 20) : P → ℝ := (f (c i)).1.ofLp
  have hproj (i) : proj B (E i) = E i := by
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp (f (c i)).2
    have he' : x = E i := congrArg (fun z : EuclideanSpace ℝ P => z.ofLp) he
    obtain ⟨y, hy⟩ := hx
    change proj B y = x at hy
    rw [← he', ← hy]
    exact proj_idem B hp hsize hmeet y
  have hOrth (i k) : dot (E i) (E k) = if i = k then 1 else 0 := by
    change dot (f (c i)).1.ofLp (f (c k)).1.ofLp = _
    rw [← euclideanInner_eq_dot]
    change inner ℝ (f (c i)) (f (c k)) = _
    have hi := f.toLinearIsometry.inner_map_map (c i) (c k)
    change inner ℝ (f (c i)) (f (c k)) = inner ℝ (c i) (c k) at hi
    rw [hi, euclideanInner_eq_dot, hC, hC, hDotBasis]
  have hOneE (i) : dot (vVec B) (E i) = 1 := by
    have h := hf none
    change f one = lift (vVec B) ⟨fun _ => 1, rfl⟩ at h
    have hs := f.toLinearIsometry.inner_map_map one (c i)
    change inner ℝ (f one) (f (c i)) = inner ℝ one (c i) at hs
    rw [h] at hs
    change inner ℝ (onto (vVec B)) (f (c i)).1 = inner ℝ one (c i) at hs
    rw [euclideanInner_eq_dot, euclideanInner_eq_dot, hOne] at hs
    exact hs
  have hRoot (p : BlockRoot B) : uVec B p.1 = E (j (e1 p)) + E (j (e2 p)) := by
    have h := hf (some p)
    change f (c (j (e1 p)) + c (j (e2 p))) =
      lift (uVec B p.1) ⟨T (basisE p.1), rfl⟩ at h
    rw [map_add] at h
    exact congrArg (fun x : U => x.1.ofLp) h.symm

  let image (p : P) : U := lift (uVec B p) ⟨T (basisE p), rfl⟩
  let coords (p : P) : X := f.symm (image p)
  have hCoords (p : P) : f (coords p) = image p := f.apply_symm_apply (image p)
  have hCoeff (p : P) (i : Fin 20) : dot (uVec B p) (E i) = (coords p).ofLp i := by
    have hh := f.toLinearIsometry.inner_map_map (coords p) (c i)
    change inner ℝ (f (coords p)) (f (c i)) = inner ℝ (coords p) (c i) at hh
    rw [hCoords] at hh
    change inner ℝ (onto (uVec B p)) (f (c i)).1 = inner ℝ (coords p) (c i) at hh
    rw [euclideanInner_eq_dot, euclideanInner_eq_dot, hC, dot_comm (coords p).ofLp] at hh
    exact hh.trans (dot_basis_left i (coords p).ofLp)
  have hPair (p q : P) : dot (uVec B p) (uVec B q) =
      ∑ i : Fin 20, dot (uVec B p) (E i) * dot (uVec B q) (E i) := by
    have hh := f.toLinearIsometry.inner_map_map (coords p) (coords q)
    change inner ℝ (f (coords p)) (f (coords q)) = inner ℝ (coords p) (coords q) at hh
    rw [hCoords, hCoords] at hh
    change inner ℝ (onto (uVec B p)) (onto (uVec B q)) = inner ℝ (coords p) (coords q) at hh
    rw [euclideanInner_eq_dot, euclideanInner_eq_dot] at hh
    simp_rw [hCoeff]
    exact hh
  have hSum (p : P) : (∑ i : Fin 20, dot (uVec B p) (E i)) = (defic B p : ℝ) := by
    have hh := f.toLinearIsometry.inner_map_map (coords p) one
    change inner ℝ (f (coords p)) (f one) = inner ℝ (coords p) one at hh
    have hn := hf none
    change f one = lift (vVec B) ⟨fun _ => 1, rfl⟩ at hn
    rw [hCoords, hn] at hh
    change inner ℝ (onto (uVec B p)) (onto (vVec B)) = inner ℝ (coords p) one at hh
    rw [euclideanInner_eq_dot, euclideanInner_eq_dot] at hh
    change dot (uVec B p) (vVec B) = dot (coords p).ofLp (fun _ => 1) at hh
    rw [dot_uVec_vVec B hp hsize hmeet] at hh
    simp_rw [hCoeff]
    simpa only [dot, mul_one] using hh.symm

  exact ⟨E, hproj, hOrth, hOneE, hRoot, hSum, hPair⟩

end Order12.Deficit20
