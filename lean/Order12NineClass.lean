import Mathlib

open Finset

namespace Order12.NineClass

abbrev Point := Fin 144
abbrev Direction := Fin 9
abbrev Label := Fin 12

/-- Nine parallel classes, each consisting of twelve lines of size twelve.
The injectivity condition says that distinct points share at most one old line. -/
structure Net where
  label : Direction → Point → Label
  card_fiber : ∀ i a, (univ.filter (fun x => label i x = a)).card = 12
  orthogonal : ∀ i j, i ≠ j → Function.Injective (fun x => (label i x, label j x))

namespace Net

def Uncovered (N : Net) (x y : Point) : Prop :=
  x ≠ y ∧ ∀ i, N.label i x ≠ N.label i y

instance (N : Net) (x y : Point) : Decidable (N.Uncovered x y) := by
  unfold Uncovered
  infer_instance

theorem uncovered_symm (N : Net) {x y : Point} (h : N.Uncovered x y) : N.Uncovered y x :=
  ⟨h.1.symm, fun i => (h.2 i).symm⟩

def common (N : Net) (x y : Point) : Finset Point :=
  univ.filter (fun z => N.Uncovered x z ∧ N.Uncovered y z)

private def oldAt (N : Net) (x : Point) (i : Direction) : Finset Point :=
  (univ.filter fun z => N.label i z = N.label i x).erase x

private theorem mem_oldAt (N : Net) (x z : Point) (i : Direction) :
    z ∈ oldAt N x i ↔ z ≠ x ∧ N.label i z = N.label i x := by
  simp [oldAt]

private theorem oldAt_unique (N : Net) {x z : Point} {i j : Direction}
    (hi : z ∈ oldAt N x i) (hj : z ∈ oldAt N x j) : i = j := by
  obtain ⟨hne, hi'⟩ := (mem_oldAt N x z i).mp hi
  have hj' := ((mem_oldAt N x z j).mp hj).2
  by_contra h
  exact hne (N.orthogonal i j h (Prod.ext hi' hj'))

private def oldNeighbors (N : Net) (x : Point) : Finset Point :=
  univ.biUnion (oldAt N x)

private theorem mem_oldNeighbors (N : Net) (x z : Point) :
    z ∈ oldNeighbors N x ↔ z ≠ x ∧ ∃ i, N.label i z = N.label i x := by
  simp only [oldNeighbors, mem_biUnion, mem_univ, true_and, mem_oldAt]
  constructor
  · rintro ⟨i, hn, hi⟩
    exact ⟨hn, i, hi⟩
  · rintro ⟨hn, i, hi⟩
    exact ⟨i, hn, hi⟩

private theorem oldNeighbors_card (N : Net) (x : Point) :
    (oldNeighbors N x).card = 99 := by
  classical
  have hdisj : ((univ : Finset Direction) : Set Direction).PairwiseDisjoint (oldAt N x) :=
    fun i _ j _ h => disjoint_left.mpr (fun _ hi hj => h (oldAt_unique N hi hj))
  have hcard (i : Direction) : (oldAt N x i).card = 11 := by
    rw [oldAt, card_erase_of_mem (by simp), N.card_fiber]
  rw [oldNeighbors, card_biUnion hdisj]
  simp [hcard]

private theorem exists_label_pair (N : Net) {i j : Direction} (h : i ≠ j) (a b : Label) :
    ∃ z, N.label i z = a ∧ N.label j z = b := by
  let f : Point → Label × Label := fun z => (N.label i z, N.label j z)
  have hEq : univ.image f = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injective _ (N.orthogonal i j h)]
    simp
  have hm : (a, b) ∈ univ.image f := by rw [hEq]; exact mem_univ _
  obtain ⟨z, _, hz⟩ := mem_image.mp hm
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

private theorem oldIntersection_card (N : Net) {x y : Point} (h : N.Uncovered x y) :
    (oldNeighbors N x ∩ oldNeighbors N y).card = 72 := by
  classical
  let I : Finset (Direction × Direction) := univ.filter (fun ij => ij.1 ≠ ij.2)
  let A (ij : Direction × Direction) := oldAt N x ij.1 ∩ oldAt N y ij.2
  have hEq : oldNeighbors N x ∩ oldNeighbors N y = I.biUnion A := by
    ext z
    constructor
    · rintro hz
      obtain ⟨hx, i, hi⟩ := (mem_oldNeighbors N x z).mp (mem_inter.mp hz).1
      obtain ⟨hy, j, hj⟩ := (mem_oldNeighbors N y z).mp (mem_inter.mp hz).2
      have hne : i ≠ j := by
        intro hij
        subst j
        exact h.2 i (hi.symm.trans hj)
      exact mem_biUnion.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _, hne⟩,
        mem_inter.mpr ⟨(mem_oldAt N x z i).mpr ⟨hx, hi⟩, (mem_oldAt N y z j).mpr ⟨hy, hj⟩⟩⟩
    · intro hz
      obtain ⟨ij, _, hz⟩ := mem_biUnion.mp hz
      obtain ⟨hx, hi⟩ := (mem_oldAt N x z ij.1).mp (mem_inter.mp hz).1
      obtain ⟨hy, hj⟩ := (mem_oldAt N y z ij.2).mp (mem_inter.mp hz).2
      exact mem_inter.mpr ⟨(mem_oldNeighbors N x z).mpr ⟨hx, ij.1, hi⟩,
        (mem_oldNeighbors N y z).mpr ⟨hy, ij.2, hj⟩⟩
  have hDisj : (I : Set (Direction × Direction)).PairwiseDisjoint A := by
    intro ij _ kl _ hn
    apply disjoint_left.mpr
    intro z hz hz'
    exact hn (Prod.ext (oldAt_unique N (mem_inter.mp hz).1 (mem_inter.mp hz').1)
      (oldAt_unique N (mem_inter.mp hz).2 (mem_inter.mp hz').2))
  have hOne (ij) (hij : ij ∈ I) : (A ij).card = 1 := by
    have hij' := (mem_filter.mp hij).2
    obtain ⟨z, hi, hj⟩ := exists_label_pair N hij' (N.label ij.1 x) (N.label ij.2 y)
    have hx : z ≠ x := fun e => h.2 ij.2 (by simpa [e] using hj)
    have hy : z ≠ y := fun e => h.2 ij.1 (by simpa [e] using hi.symm)
    apply card_eq_one.mpr
    refine ⟨z, ?_⟩
    ext u
    rw [mem_singleton]
    constructor
    · intro hu
      obtain ⟨_, hi'⟩ := (mem_oldAt N x u ij.1).mp (mem_inter.mp hu).1
      obtain ⟨_, hj'⟩ := (mem_oldAt N y u ij.2).mp (mem_inter.mp hu).2
      exact N.orthogonal _ _ hij' (Prod.ext (hi'.trans hi.symm) (hj'.trans hj.symm))
    · rintro rfl
      exact mem_inter.mpr ⟨(mem_oldAt N x z ij.1).mpr ⟨hx,hi⟩,
        (mem_oldAt N y z ij.2).mpr ⟨hy,hj⟩⟩
  have hI : I.card = 72 := by decide
  rw [hEq, card_biUnion hDisj, sum_congr rfl hOne]
  simpa using hI

/-- Every uncovered pair has exactly sixteen common neighbors. -/
theorem common_card (N : Net) {x y : Point} (h : N.Uncovered x y) :
    (N.common x y).card = 16 := by
  classical
  let U := (univ.erase x).erase y
  let O := oldNeighbors N x ∪ oldNeighbors N y
  have hx : x ∈ (univ : Finset Point) := mem_univ _
  have hy : y ∈ (univ.erase x : Finset Point) := mem_erase.mpr ⟨h.1.symm, mem_univ _⟩
  have hU : U.card = 142 := by
    rw [U, card_erase_of_mem hy, card_erase_of_mem hx]
    decide
  have hO : O.card = 126 := by
    have hh := card_union_add_card_inter (oldNeighbors N x) (oldNeighbors N y)
    change O.card + _ = _ at hh
    rw [oldIntersection_card N h, oldNeighbors_card, oldNeighbors_card] at hh
    omega
  have hSub : O ⊆ U := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨hne,i,hi⟩ := (mem_oldNeighbors N x z).mp hz
      have hzy : z ≠ y := fun e => h.2 i (by simpa [e] using hi.symm)
      simp [U, hne, hzy]
    · obtain ⟨hne,i,hi⟩ := (mem_oldNeighbors N y z).mp hz
      have hzx : z ≠ x := fun e => h.2 i (by simpa [e] using hi)
      simp [U, hne, hzx]
  have hEq : N.common x y = U \ O := by
    ext z
    constructor
    · intro hz
      obtain ⟨hx', hy'⟩ := (mem_filter.mp hz).2
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy'.1.symm,
        mem_erase.mpr ⟨hx'.1.symm, mem_univ _⟩⟩, ?_⟩
      intro ho
      rcases mem_union.mp ho with hox | hoy
      · obtain ⟨_, i, hi⟩ := (mem_oldNeighbors N x z).mp hox
        exact hx'.2 i hi.symm
      · obtain ⟨_, i, hi⟩ := (mem_oldNeighbors N y z).mp hoy
        exact hy'.2 i hi.symm
    · intro hz
      obtain ⟨hu, hn⟩ := mem_sdiff.mp hz
      have hzy := (mem_erase.mp hu).1
      have hzx := (mem_erase.mp (mem_erase.mp hu).2).1
      refine mem_filter.mpr ⟨mem_univ _, ⟨hzx.symm, ?_⟩, ⟨hzy.symm, ?_⟩⟩
      · intro i hi
        exact hn (mem_union_left _ ((mem_oldNeighbors N x z).mpr ⟨hzx, i, hi.symm⟩))
      · intro i hi
        exact hn (mem_union_right _ ((mem_oldNeighbors N y z).mpr ⟨hzy, i, hi.symm⟩))
  rw [hEq, card_sdiff_of_subset hSub, hU, hO]

end Net

end Order12.NineClass
