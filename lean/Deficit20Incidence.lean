import Mathlib

open scoped BigOperators Matrix

namespace Order12.Deficit20

def incidenceMatrix {P L : Type} [DecidableEq P] (blocks : L → Finset P) : Matrix L P ℤ :=
  fun l p => if p ∈ blocks l then 1 else 0

def columnDegree {P L : Type} [Fintype L] (B : Matrix L P ℤ) : P → ℤ :=
  Bᵀ *ᵥ (fun _ => 1)

def columnDefect {P L : Type} [Fintype L] (B : Matrix L P ℤ) : P → ℤ :=
  fun p => 13 - columnDegree B p

def residualMatrix {P L : Type} [Fintype L] [DecidableEq P]
    (B : Matrix L P ℤ) : Matrix P P ℤ :=
  12 + Matrix.vecMulVec (fun _ => 1) (fun _ => 1) - Bᵀ * B

theorem incidenceRows {P L : Type} [Fintype P] [DecidableEq P]
    (blocks : L → Finset P) (hsize : ∀ l, (blocks l).card = 13) :
    incidenceMatrix blocks *ᵥ (fun _ => 1) = fun _ => 13 := by
  funext l
  change (∑ p, (if p ∈ blocks l then (1 : ℤ) else 0) * 1) = 13
  simp [hsize]

theorem incidenceGram {P L : Type} [Fintype P] [DecidableEq P] [DecidableEq L]
    (blocks : L → Finset P) (hsize : ∀ l, (blocks l).card = 13)
    (hmeet : ∀ l m, l ≠ m → (blocks l ∩ blocks m).card = 1) :
    incidenceMatrix blocks * (incidenceMatrix blocks)ᵀ =
      12 + Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
  ext l m
  have hdot : (∑ p, incidenceMatrix blocks l p * incidenceMatrix blocks m p) =
      ((blocks l ∩ blocks m).card : ℤ) := by
    calc
      (∑ p, incidenceMatrix blocks l p * incidenceMatrix blocks m p) =
          ∑ p, if p ∈ blocks l ∩ blocks m then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases h1 : p ∈ blocks l <;> by_cases h2 : p ∈ blocks m <;>
          simp [incidenceMatrix, h1, h2]
      _ = _ := by rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  change (∑ p, incidenceMatrix blocks l p * incidenceMatrix blocks m p) =
    (12 : Matrix L L ℤ) l m + 1 * 1
  rw [hdot]
  by_cases e : l = m
  · subst m
    simp [hsize, Matrix.ofNat_apply]
  · simp [hmeet l m e, Matrix.ofNat_apply, e]

theorem residualIdentities {P L : Type} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    (B : Matrix L P ℤ)
    (hP : Fintype.card P = 157) (hL : Fintype.card L = 137)
    (hRows : B *ᵥ (fun _ => 1) = fun _ => 13)
    (hGram : B * Bᵀ = 12 + Matrix.vecMulVec (fun _ => 1) (fun _ => 1)) :
    let G := residualMatrix B
    let d := columnDefect B
    Gᵀ = G ∧
      G * G = 12 * G + Matrix.vecMulVec d d ∧
      G *ᵥ (fun _ => 1) = 13 • d ∧
      G * Bᵀ = Matrix.vecMulVec d (fun _ => 1) ∧
      G *ᵥ d = 32 • d ∧
      (∑ p, d p) = 260 ∧ (∑ p, d p * (d p - 2)) = 120 := by
  classical
  let u : P → ℤ := fun _ => 1
  let w : L → ℤ := fun _ => 1
  let r := columnDegree B
  let d := columnDefect B
  let G := residualMatrix B
  have hD : d = (13 : ℤ) • u - r := by ext p; simp [d, columnDefect, r, u]
  have hR : Bᵀ *ᵥ w = r := rfl
  have hRT : w ᵥ* B = r := (Matrix.mulVec_transpose B w).symm
  have hBrow : B *ᵥ u = (13 : ℤ) • w := by
    funext l
    change (B *ᵥ (fun _ => 1)) l = 13
    exact congrFun hRows l
  have hRT' : u ᵥ* Bᵀ = (13 : ℤ) • w := by
    rwa [Matrix.vecMul_transpose]
  have hJu : u ⬝ᵥ u = 157 := by simp [dotProduct, u, hP]
  have hJw : w ⬝ᵥ w = 137 := by simp [dotProduct, w, hL]
  have hSym : Gᵀ = G := by simp [G, residualMatrix, Matrix.transpose_mul]
  have hGu : G *ᵥ u = (13 : ℤ) • d := by
    change (12 + Matrix.vecMulVec u u - Bᵀ * B) *ᵥ u = _
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.ofNat_mulVec, Matrix.vecMulVec_mulVec,
      hJu, ← Matrix.mulVec_mulVec, hBrow,
      Matrix.mulVec_smul, hR, hD]
    ext p
    simp [u]
    ring
  have h12 {X : Type} [DecidableEq X] : (12 : Matrix X X ℤ) = (12 : ℤ) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.ofNat_apply, hij]
  have hGB : G * Bᵀ = Matrix.vecMulVec d w := by
    change (12 + Matrix.vecMulVec u u - Bᵀ * B) * Bᵀ = _
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc Bᵀ B Bᵀ, hGram, Matrix.mul_add, Matrix.vecMulVec_mul,
      hRT', Matrix.mul_vecMulVec, hR, hD, Matrix.sub_vecMulVec]
    rw [h12 (X := P), h12 (X := L), Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    ext p l
    simp [u, w, Matrix.vecMulVec_apply]
  have hGG : G * G = 12 * G + Matrix.vecMulVec d d := by
    change G * (12 + Matrix.vecMulVec u u - Bᵀ * B) = _
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_vecMulVec, hGu, ← Matrix.mul_assoc G Bᵀ B,
      hGB, Matrix.vecMulVec_mul, hRT, hD, Matrix.vecMulVec_sub]
    rw [h12 (X := P), Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    ext p q
    simp [Matrix.vecMulVec_apply]
    ring
  have hGd : G *ᵥ d = (32 : ℤ) • d := by
    rw [hD, Matrix.mulVec_sub, Matrix.mulVec_smul, hGu]
    have hGr : G *ᵥ r = (137 : ℤ) • d := by
      rw [← hR, Matrix.mulVec_mulVec, hGB, Matrix.vecMulVec_mulVec, hJw]
      funext p
      change d p * 137 = 137 * d p
      ring
    rw [hGr]
    ext p
    simp [hD]
    ring
  have hmass : ∑ p, d p = 260 := by
    have hrSum : u ⬝ᵥ r = 1781 := by
      rw [← hR, Matrix.dotProduct_transpose_mulVec, hBrow,
        dotProduct_smul, hJw]
      decide
    have hm' : u ⬝ᵥ d = 260 := by
      rw [hD, dotProduct_sub, dotProduct_smul, hJu, hrSum]
      decide
    simpa [u, dotProduct] using hm'
  have hexcess : ∑ p, d p * (d p - 2) = 120 := by
    have h := Matrix.dotProduct_transpose_mulVec G u d
    rw [hSym, hGd, hGu, dotProduct_smul, dotProduct_smul] at h
    have hm : u ⬝ᵥ d = 260 := by simpa [dotProduct, u] using hmass
    rw [hm] at h
    have hsq : ∑ p, d p * d p = 640 := by
      simp only [smul_eq_mul, dotProduct] at h
      omega
    calc
      (∑ p, d p * (d p - 2)) = ∑ p, (d p * d p - 2 * d p) := by
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = 120 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsq, hmass]
        norm_num
  exact ⟨hSym, hGG, hGu, hGB, hGd, hmass, hexcess⟩

end Order12.Deficit20

namespace Order12.Deficit20

private theorem incidenceColumnPair {P L : Type} [Fintype L] [DecidableEq P]
    (blocks : L → Finset P) (p q : P) :
    ((incidenceMatrix blocks)ᵀ * incidenceMatrix blocks) p q =
      ((Finset.univ.filter (fun l => p ∈ blocks l ∧ q ∈ blocks l)).card : ℤ) := by
  change (∑ l, incidenceMatrix blocks l p * incidenceMatrix blocks l q) = _
  calc
    _ = ∑ l, if p ∈ blocks l ∧ q ∈ blocks l then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hp : p ∈ blocks l <;> by_cases hq : q ∈ blocks l <;>
        simp [incidenceMatrix, hp, hq]
    _ = _ := Finset.sum_boole _ _

theorem residualEntries {P L : Type} [Fintype L] [DecidableEq P]
    (blocks : L → Finset P) (hmeet : ∀ l m, l ≠ m → (blocks l ∩ blocks m).card = 1) :
    (∀ p, residualMatrix (incidenceMatrix blocks) p p = columnDefect (incidenceMatrix blocks) p) ∧
    (∀ p q, p ≠ q → residualMatrix (incidenceMatrix blocks) p q = 0 ∨
      residualMatrix (incidenceMatrix blocks) p q = 1) := by
  classical
  constructor
  · intro p
    have hd : columnDegree (incidenceMatrix blocks) p =
        ((Finset.univ.filter fun l => p ∈ blocks l).card : ℤ) := by
      change (∑ l, (if p ∈ blocks l then (1 : ℤ) else 0) * 1) = _
      simp
    simp [residualMatrix, columnDefect, Matrix.ofNat_apply, Matrix.vecMulVec_apply,
      incidenceColumnPair, hd]
  · intro p q hpq
    let S := Finset.univ.filter (fun l => p ∈ blocks l ∧ q ∈ blocks l)
    have hS : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro l hl m hm
      by_contra hne
      have hp' : p ∈ blocks l ∩ blocks m :=
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hl).2.1, (Finset.mem_filter.mp hm).2.1⟩
      have hq' : q ∈ blocks l ∩ blocks m :=
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hl).2.2, (Finset.mem_filter.mp hm).2.2⟩
      exact hpq ((Finset.card_le_one.mp (le_of_eq (hmeet l m hne))) p hp' q hq')
    have hG : residualMatrix (incidenceMatrix blocks) p q = 1 - (S.card : ℤ) := by
      simp [residualMatrix, Matrix.ofNat_apply, Matrix.vecMulVec_apply, hpq,
        incidenceColumnPair, S]
    rw [hG]
    omega

end Order12.Deficit20
