import Mathlib

open Finset

set_option maxRecDepth 4096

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
    · intro he
      subst u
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
    change ((univ.erase x).erase y).card = 142
    rw [card_erase_of_mem hy, card_erase_of_mem hx]
    simp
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


/-- A candidate new line has twelve points, with no pair on an old line. -/
def IsTransversal (N : Net) (L : Finset Point) : Prop :=
  L.card = 12 ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → N.Uncovered x y

instance (N : Net) (L : Finset Point) : Decidable (N.IsTransversal L) := by
  unfold IsTransversal
  infer_instance

def recovered (N : Net) (x y : Point) : Finset Point :=
  insert x (insert y ((N.common x y).filter
    (fun z => 9 ≤ ((N.common x y).filter (N.Uncovered z)).card)))

private theorem transversal_label_unique (N : Net) {T : Finset Point}
    (hT : N.IsTransversal T) (i : Direction) (a : Label) :
    ∃! z, z ∈ T ∧ N.label i z = a := by
  have hInj : Set.InjOn (N.label i) T := by
    intro x hx y hy he
    by_contra hne
    exact (hT.2 x hx y hy hne).2 i he
  have hEq : T.image (N.label i) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hInj, hT.1]
    simp
  have ha : a ∈ T.image (N.label i) := by rw [hEq]; exact mem_univ _
  obtain ⟨z,hz,hza⟩ := mem_image.mp ha
  exact ⟨z, ⟨hz,hza⟩, fun x hx => hInj hx.1 hz (hx.2.trans hza.symm)⟩

private theorem outside_transversal_degree (N : Net) {T : Finset Point} {z : Point}
    (hT : N.IsTransversal T) (hz : z ∉ T) :
    (T.filter (N.Uncovered z)).card = 3 := by
  classical
  let S (i : Direction) := T.filter (fun w => N.label i w = N.label i z)
  have hOne (i : Direction) : (S i).card = 1 := by
    apply card_eq_one.mpr
    obtain ⟨w,hw,hu⟩ := transversal_label_unique N hT i (N.label i z)
    refine ⟨w, ?_⟩
    ext v
    simp only [S, mem_filter, mem_singleton]
    exact ⟨fun h => hu v h, fun h => h.symm ▸ hw⟩
  have hDisj : ((univ : Finset Direction) : Set Direction).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro w hi hj
    exact hz ((N.orthogonal i j hij
      (Prod.ext (mem_filter.mp hi).2 (mem_filter.mp hj).2)) ▸ (mem_filter.mp hi).1)
  let C := univ.biUnion S
  have hc : C.card = 9 := by
    change (univ.biUnion S).card = 9
    rw [card_biUnion hDisj, sum_congr rfl (fun i _ => hOne i)]
    simp
  have hs : C ⊆ T := by
    intro w hw
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hi).1
  have heq : T.filter (N.Uncovered z) = T \ C := by
    ext w
    simp only [mem_filter, mem_sdiff, C, mem_biUnion, mem_univ, true_and, S]
    constructor
    · rintro ⟨hw, hu⟩
      exact ⟨hw, fun ⟨i, _, he⟩ => hu.2 i he.symm⟩
    · rintro ⟨hw, hn⟩
      exact ⟨hw, fun e => hz (e.symm ▸ hw), fun i e => hn ⟨i, hw, e.symm⟩⟩
  rw [heq, card_sdiff_of_subset hs, hT.1, hc]

/-- The degree threshold recovers any transversal through the given pair. -/
theorem recovered_eq_transversal (N : Net) {T : Finset Point} {x y : Point}
    (hT : N.IsTransversal T) (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) :
    N.recovered x y = T := by
  classical
  let U := (T.erase x).erase y
  let C := N.common x y
  have hye : y ∈ T.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hu : U.card = 10 := by
    change ((T.erase x).erase y).card = 10
    rw [card_erase_of_mem hye, card_erase_of_mem hx, hT.1]
  have hup : U ⊆ C := by
    intro z hz
    obtain ⟨hzy, hrest⟩ := mem_erase.mp hz
    obtain ⟨hzx, hz'⟩ := mem_erase.mp hrest
    exact mem_filter.mpr ⟨mem_univ _, hT.2 x hx z hz' hzx.symm, hT.2 y hy z hz' hzy.symm⟩
  have hc : C.card = 16 := common_card N (hT.2 x hx y hy hxy)
  have hScore (z : Point) (hz : z ∈ C) :
      9 ≤ (C.filter (N.Uncovered z)).card ↔ z ∈ U := by
    constructor
    · intro high
      by_contra hzU
      have hzC := (mem_filter.mp hz).2
      have hzT : z ∉ T := fun h => hzU
        (mem_erase.mpr ⟨hzC.2.1.symm, mem_erase.mpr ⟨hzC.1.1.symm, h⟩⟩)
      let E := T.filter (N.Uncovered z)
      let D := C.filter (N.Uncovered z)
      have he : E.card = 3 := outside_transversal_degree N hT hzT
      have hex : x ∈ E := mem_filter.mpr ⟨hx, uncovered_symm N hzC.1⟩
      have hey : y ∈ E.erase x :=
        mem_erase.mpr ⟨hxy.symm, mem_filter.mpr ⟨hy, uncovered_symm N hzC.2⟩⟩
      have hi : (D ∩ U).card ≤ 1 := by
        have hs : D ∩ U ⊆ (E.erase x).erase y := by
          intro w hw
          obtain ⟨hwy, hrest⟩ := mem_erase.mp (mem_inter.mp hw).2
          obtain ⟨hwx, hwt⟩ := mem_erase.mp hrest
          exact mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx,
            mem_filter.mpr ⟨hwt, (mem_filter.mp (mem_inter.mp hw).1).2⟩⟩⟩
        have hh := card_le_card hs
        rw [card_erase_of_mem hey, card_erase_of_mem hex, he] at hh
        exact hh
      have hd : (D \ U).card ≤ 5 := by
        have hs : D \ U ⊆ (C \ U).erase z := by
          intro w hw
          obtain ⟨hwD, hwU⟩ := mem_sdiff.mp hw
          obtain ⟨hwC, hwz⟩ := mem_filter.mp hwD
          exact mem_erase.mpr ⟨hwz.1.symm, mem_sdiff.mpr ⟨hwC, hwU⟩⟩
        have hh := card_le_card hs
        rw [card_erase_of_mem (mem_sdiff.mpr ⟨hz,hzU⟩), card_sdiff_of_subset hup, hc, hu] at hh
        exact hh
      have split := card_sdiff_add_card_inter D U
      change 9 ≤ D.card at high
      omega
    · intro hzU
      have hsub : U.erase z ⊆ C.filter (N.Uncovered z) := by
        intro w hw
        obtain ⟨hne, hwU⟩ := mem_erase.mp hw
        have hzt : z ∈ T := mem_of_mem_erase (mem_of_mem_erase hzU)
        have hwt : w ∈ T := mem_of_mem_erase (mem_of_mem_erase hwU)
        exact mem_filter.mpr ⟨hup hwU, hT.2 z hzt w hwt hne.symm⟩
      have hh := card_le_card hsub
      rw [card_erase_of_mem hzU, hu] at hh
      exact hh
  have hp : C.filter (fun z => 9 ≤ (C.filter (N.Uncovered z)).card) = U := by
    ext z
    exact ⟨fun h => (hScore z (mem_filter.mp h).1).mp (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨hup h, (hScore z (hup h)).mpr h⟩⟩
  change insert x (insert y (C.filter _)) = T
  rw [hp]
  change insert x (insert y ((T.erase x).erase y)) = T
  rw [insert_erase hye, insert_erase hx]

def Completes (N : Net) (newLines : Finset (Finset Point)) : Prop :=
  (∀ L ∈ newLines, N.IsTransversal L) ∧
    ∀ x y, N.Uncovered x y → ∃! L, L ∈ newLines ∧ x ∈ L ∧ y ∈ L

/-- The computed list of lines, using only the old nine classes. -/
def newLines (N : Net) : Finset (Finset Point) :=
  (univ.filter (fun p : Point × Point => N.Uncovered p.1 p.2)).image
    (fun p => N.recovered p.1 p.2)

theorem completes_iff_local (N : Net) :
    (∃! L, N.Completes L) ↔
      ∀ x y, N.Uncovered x y → N.IsTransversal (N.recovered x y) := by
  constructor
  · rintro ⟨L, hL, _⟩ x y h
    obtain ⟨T, ⟨hT, hx, hy⟩, _⟩ := hL.2 x y h
    rw [recovered_eq_transversal N (hL.1 T hT) hx hy h.1]
    exact hL.1 T hT
  · intro h
    have hMem (x y) (hxy : N.Uncovered x y) : N.recovered x y ∈ N.newLines :=
      mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_univ _, hxy⟩, rfl⟩
    have hNew (T) (hT : T ∈ N.newLines) : N.IsTransversal T := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hT
      exact h p.1 p.2 (mem_filter.mp hp).2
    refine ⟨N.newLines, ⟨hNew, ?_⟩, ?_⟩
    · intro x y hxy
      exact ⟨N.recovered x y, ⟨hMem x y hxy, by simp [recovered], by simp [recovered]⟩,
        fun S hS => (recovered_eq_transversal N (hNew S hS.1) hS.2.1 hS.2.2 hxy.1).symm⟩
    · intro L hL
      ext T
      constructor
      · intro hT
        have hGood := hL.1 T hT
        have hcard : 1 < T.card := by rw [hGood.1]; decide
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hcard
        have hc := hGood.2 x hx y hy hxy
        rw [← recovered_eq_transversal N hGood hx hy hxy]
        exact hMem x y hc
      · intro hT
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hT
        have hh : N.Uncovered p.1 p.2 := (mem_filter.mp hp).2
        obtain ⟨S,⟨hS,hx,hy⟩,_⟩ := hL.2 p.1 p.2 hh
        rw [recovered_eq_transversal N (hL.1 S hS) hx hy hh.1]
        exact hS

theorem exists_completion_iff_local (N : Net) :
    (∃ L, N.Completes L) ↔
      ∀ x y, N.Uncovered x y → N.IsTransversal (N.recovered x y) := by
  constructor
  · rintro ⟨L,hL⟩ x y h
    obtain ⟨T,⟨hT,hx,hy⟩,_⟩ := hL.2 x y h
    rw [recovered_eq_transversal N (hL.1 T hT) hx hy h.1]
    exact hL.1 T hT
  · intro h
    obtain ⟨L,hL,_⟩ := (completes_iff_local N).mpr h
    exact ⟨L,hL⟩


def oldLine (N : Net) (i : Direction) (a : Label) : Finset Point :=
  univ.filter (fun z => N.label i z = a)

def oldLines (N : Net) : Finset (Finset Point) :=
  univ.image (fun ia : Direction × Label => N.oldLine ia.1 ia.2)

theorem oldLines_card (N : Net) : N.oldLines.card = 108 := by
  have hInj : Function.Injective (fun ia : Direction × Label => N.oldLine ia.1 ia.2) := by
    intro a b h
    obtain ⟨i,k⟩ := a
    obtain ⟨j,l⟩ := b
    change N.oldLine i k = N.oldLine j l at h
    have hsize : 1 < (N.oldLine i k).card := by
      change 1 < (univ.filter (fun x => N.label i x = k)).card
      rw [N.card_fiber]
      decide
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hsize
    have hxi := (mem_filter.mp hx).2
    have hyi := (mem_filter.mp hy).2
    have hxj := (mem_filter.mp (h ▸ hx)).2
    have hyj := (mem_filter.mp (h ▸ hy)).2
    have hij : i = j := by
      by_contra hij
      exact hxy (N.orthogonal i j hij (Prod.ext (hxi.trans hyi.symm) (hxj.trans hyj.symm)))
    subst j
    exact Prod.ext rfl (hxi.symm.trans hxj)
  rw [oldLines, card_image_of_injective _ hInj]
  simp

private theorem old_contains_pair (N : Net) {x y : Point} {T : Finset Point}
    (hT : T ∈ N.oldLines) (hx : x ∈ T) (hy : y ∈ T) :
    ∃ i, N.label i x = N.label i y ∧ T = N.oldLine i (N.label i x) := by
  obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp hT
  have hxa := (mem_filter.mp hx).2
  have hya := (mem_filter.mp hy).2
  exact ⟨i,hxa.trans hya.symm,by rw [hxa]⟩

/-- A uniform affine line family extending the nine old classes. -/
def IsAffineCompletion (N : Net) (lines : Finset (Finset Point)) : Prop :=
  N.oldLines ⊆ lines ∧
  (∀ L ∈ lines, L.card = 12) ∧
  ∀ x y, x ≠ y → ∃! L, L ∈ lines ∧ x ∈ L ∧ y ∈ L

private theorem union_isAffineCompletion (N : Net) {D : Finset (Finset Point)}
    (hD : N.Completes D) : N.IsAffineCompletion (N.oldLines ∪ D) := by
  refine ⟨subset_union_left, ?_, ?_⟩
  · intro L hL
    rcases mem_union.mp hL with hL | hL
    · obtain ⟨p,_,rfl⟩ := mem_image.mp hL
      exact N.card_fiber p.1 p.2
    · exact (hD.1 L hL).1
  · intro x y hn
    by_cases hxy : N.Uncovered x y
    · obtain ⟨L,⟨hL,hx,hy⟩,hu⟩ := hD.2 x y hxy
      refine ⟨L,⟨mem_union_right _ hL,hx,hy⟩,?_⟩
      intro T hT
      rcases mem_union.mp hT.1 with hOld | hNew
      · obtain ⟨i,hi,_⟩ := old_contains_pair N hOld hT.2.1 hT.2.2
        exact False.elim (hxy.2 i hi)
      · exact hu T ⟨hNew,hT.2⟩
    · have hExists : ∃ i, N.label i x = N.label i y := by
        by_contra hh
        exact hxy ⟨hn,fun i hi => hh ⟨i,hi⟩⟩
      obtain ⟨i,hi⟩ := hExists
      let L := N.oldLine i (N.label i x)
      have hL : L ∈ N.oldLines := mem_image.mpr ⟨(i,N.label i x),mem_univ _,rfl⟩
      refine ⟨L,⟨mem_union_left _ hL, by simp [L,oldLine], by simp [L,oldLine,hi]⟩,?_⟩
      intro T hT
      rcases mem_union.mp hT.1 with hOld | hNew
      · obtain ⟨j,hj,hEq⟩ := old_contains_pair N hOld hT.2.1 hT.2.2
        have hij : i = j := by
          by_contra hne
          exact hn (N.orthogonal i j hne (Prod.ext hi hj))
        simpa [L, ← hij] using hEq
      · exact False.elim (hxy ((hD.1 T hNew).2 x hT.2.1 y hT.2.2 hn))

private theorem difference_completes (N : Net) {L : Finset (Finset Point)}
    (hL : N.IsAffineCompletion L) : N.Completes (L \ N.oldLines) := by
  constructor
  · intro T hT
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hT
    refine ⟨hL.2.1 T ht, fun x hx y hy hxy => ⟨hxy, ?_⟩⟩
    intro i he
    let S := N.oldLine i (N.label i x)
    have hs : S ∈ N.oldLines := mem_image.mpr ⟨(i,N.label i x),mem_univ _,rfl⟩
    have hxS : x ∈ S := by simp [S,oldLine]
    have hyS : y ∈ S := by simp [S,oldLine,he]
    obtain ⟨U,_,hU⟩ := hL.2.2 x y hxy
    have hEq : T = S := (hU T ⟨ht,hx,hy⟩).trans (hU S ⟨hL.1 hs,hxS,hyS⟩).symm
    exact hn (hEq.symm ▸ hs)
  · intro x y h
    obtain ⟨T,⟨ht,hx,hy⟩,hUnique⟩ := hL.2.2 x y h.1
    have hn : T ∉ N.oldLines := by
      intro hOld
      obtain ⟨i,he,_⟩ := old_contains_pair N hOld hx hy
      exact h.2 i he
    exact ⟨T,⟨mem_sdiff.mpr ⟨ht,hn⟩,hx,hy⟩,
      fun S hS => hUnique S ⟨(mem_sdiff.mp hS.1).1,hS.2⟩⟩

/-- Exactly one affine completion exists iff every uncovered pair passes the
sixteen-point degree test. The original nine directions are preserved. -/
theorem affine_completion_iff_local (N : Net) :
    (∃! L, N.IsAffineCompletion L) ↔
      ∀ x y, N.Uncovered x y → N.IsTransversal (N.recovered x y) := by
  constructor
  · rintro ⟨L,hL,_⟩
    exact (exists_completion_iff_local N).mp ⟨_,difference_completes N hL⟩
  · intro h
    obtain ⟨D,hD,hUnique⟩ := (completes_iff_local N).mpr h
    refine ⟨N.oldLines ∪ D, union_isAffineCompletion N hD, ?_⟩
    intro L hL
    have he := hUnique _ (difference_completes N hL)
    rw [← he]
    ext T
    constructor
    · intro hT
      by_cases ho : T ∈ N.oldLines
      · exact mem_union_left _ ho
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hT,ho⟩)
    · intro hT
      rcases mem_union.mp hT with ho | hn
      · exact hL.1 ho
      · exact (mem_sdiff.mp hn).1

theorem affine_exists_iff_local (N : Net) :
    (∃ L, N.IsAffineCompletion L) ↔
      ∀ x y, N.Uncovered x y → N.IsTransversal (N.recovered x y) := by
  constructor
  · rintro ⟨L,hL⟩
    exact (exists_completion_iff_local N).mp ⟨_,difference_completes N hL⟩
  · intro h
    obtain ⟨L,hL,_⟩ := (affine_completion_iff_local N).mpr h
    exact ⟨L,hL⟩


/-- Executable check of the local certificates on every uncovered pair. -/
def localCheck (N : Net) : Bool :=
  decide (∀ x y, N.Uncovered x y → N.IsTransversal (N.recovered x y))

theorem localCheck_iff (N : Net) :
    N.localCheck = true ↔ ∃! L, N.IsAffineCompletion L := by
  rw [affine_completion_iff_local]
  simp [localCheck]

section Affine

variable {N : Net} {lines : Finset (Finset Point)}

private theorem eq_of_two_points (h : N.IsAffineCompletion lines)
    {S T : Finset Point} (hs : S ∈ lines) (ht : T ∈ lines)
    {x y : Point} (hne : x ≠ y)
    (hxS : x ∈ S) (hyS : y ∈ S) (hxT : x ∈ T) (hyT : y ∈ T) : S = T :=
  (h.2.2 x y hne).unique ⟨hs,hxS,hyS⟩ ⟨ht,hxT,hyT⟩

def pencil (lines : Finset (Finset Point)) (x : Point) : Finset (Finset Point) :=
  lines.filter (fun S => x ∈ S)

theorem pencil_card (h : N.IsAffineCompletion lines) (x : Point) :
    (pencil lines x).card = 13 := by
  classical
  let P := pencil lines x
  have hDisj : (P : Set (Finset Point)).PairwiseDisjoint (fun S => S.erase x) := by
    intro S hs T ht hn
    apply disjoint_left.mpr
    intro y hyS hyT
    exact hn (eq_of_two_points h (mem_filter.mp hs).1 (mem_filter.mp ht).1
      (mem_erase.mp hyS).1.symm (mem_filter.mp hs).2 (mem_erase.mp hyS).2
      (mem_filter.mp ht).2 (mem_erase.mp hyT).2)
  have hUnion : P.biUnion (fun S => S.erase x) = univ.erase x := by
    ext y
    constructor
    · intro hy
      obtain ⟨S,_,hyS⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hyS).1,mem_univ _⟩
    · intro hy
      have hn := (mem_erase.mp hy).1
      obtain ⟨S,⟨hs,hx,hyS⟩,_⟩ := h.2.2 x y hn.symm
      exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hs,hx⟩,mem_erase.mpr ⟨hn,hyS⟩⟩
  have hSize (S) (hs : S ∈ P) : (S.erase x).card = 11 := by
    rw [card_erase_of_mem (mem_filter.mp hs).2, h.2.1 S (mem_filter.mp hs).1]
  have hg := congrArg Finset.card hUnion
  rw [card_biUnion hDisj, sum_congr rfl hSize, card_erase_of_mem (mem_univ x)] at hg
  have hConst : (∑ _T ∈ P, (11 : ℕ)) = P.card * 11 := by simp [nsmul_eq_mul]
  have hPoints : (univ : Finset Point).card = 144 := by simp
  rw [hConst, hPoints] at hg
  change P.card = 13
  omega

/-- Playfair's axiom, including the case of a point on the given line. -/
theorem exists_unique_parallel_through (h : N.IsAffineCompletion lines)
    {A : Finset Point} (hA : A ∈ lines) (x : Point) :
    ∃! T, T ∈ lines ∧ x ∈ T ∧ (T = A ∨ Disjoint T A) := by
  classical
  by_cases hx : x ∈ A
  · refine ⟨A,⟨hA,hx,Or.inl rfl⟩,?_⟩
    rintro T ⟨_,ht,rfl | hd⟩
    · rfl
    · exact False.elim (disjoint_left.mp hd ht hx)
  let P := pencil lines x
  let S := P.filter (fun T => (T ∩ A).Nonempty)
  have hHit (T) (ht : T ∈ S) : ∃! y, y ∈ T ∧ y ∈ A := by
    obtain ⟨y,hy⟩ := (mem_filter.mp ht).2
    refine ⟨y, mem_inter.mp hy, ?_⟩
    intro z hz
    by_contra hn
    have hEq := eq_of_two_points h (mem_filter.mp (mem_filter.mp ht).1).1 hA
      hn hz.1 (mem_inter.mp hy).1 hz.2 (mem_inter.mp hy).2
    exact hx (hEq ▸ (mem_filter.mp (mem_filter.mp ht).1).2)
  have hS : S.card = A.card := by
    classical
    let f (T) (ht : T ∈ S) := (hHit T ht).exists.choose
    have hf (T) (ht : T ∈ S) : f T ht ∈ T ∧ f T ht ∈ A :=
      (hHit T ht).exists.choose_spec
    apply card_bij f
    · intro T ht
      exact (hf T ht).2
    · intro U hu V hv he
      have hux := mem_filter.mp (mem_filter.mp hu).1
      have hvx := mem_filter.mp (mem_filter.mp hv).1
      have hn : x ≠ f U hu := fun e => hx (e.symm ▸ (hf U hu).2)
      exact eq_of_two_points h hux.1 hvx.1 hn hux.2 (hf U hu).1 hvx.2 (he.symm ▸ (hf V hv).1)
    · intro y hy
      have hn : x ≠ y := fun e => hx (e.symm ▸ hy)
      obtain ⟨T,⟨ht,hxt,hyt⟩,_⟩ := h.2.2 x y hn
      have hTS : T ∈ S := mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hxt⟩, ⟨y,mem_inter.mpr ⟨hyt,hy⟩⟩⟩
      exact ⟨T,hTS,(hHit T hTS).unique (hf T hTS) ⟨hyt,hy⟩⟩
  have hSub : S ⊆ P := filter_subset _ _
  have hOne : (P \ S).card = 1 := by
    rw [card_sdiff_of_subset hSub, hS, h.2.1 A hA]
    change (pencil lines x).card - 12 = 1
    rw [pencil_card h]
  have hMem (T) : T ∈ P \ S ↔ T ∈ lines ∧ x ∈ T ∧ (T = A ∨ Disjoint T A) := by
    constructor
    · intro ht
      obtain ⟨htP,htS⟩ := mem_sdiff.mp ht
      have hf := mem_filter.mp htP
      refine ⟨hf.1,hf.2,Or.inr (disjoint_left.mpr ?_)⟩
      intro y hyt hya
      exact htS (mem_filter.mpr ⟨htP, ⟨y,mem_inter.mpr ⟨hyt,hya⟩⟩⟩)
    · rintro ⟨ht,hxt,he | hd⟩
      · exact False.elim (hx (he ▸ hxt))
      · apply mem_sdiff.mpr
        refine ⟨mem_filter.mpr ⟨ht,hxt⟩, ?_⟩
        intro htS
        obtain ⟨y,hy⟩ := (mem_filter.mp htS).2
        exact disjoint_left.mp hd (mem_inter.mp hy).1 (mem_inter.mp hy).2
  obtain ⟨T,hT⟩ := card_eq_one.mp hOne
  refine ⟨T,(hMem T).mp (by rw [hT]; exact mem_singleton_self _),?_⟩
  intro U hU
  have hh := (hMem U).mpr hU
  rw [hT] at hh
  exact mem_singleton.mp hh

theorem affine_line_count (h : N.IsAffineCompletion lines) : lines.card = 156 := by
  classical
  have hrow (x : Point) : (∑ T ∈ lines, if x ∈ T then (1 : ℕ) else 0) = 13 := by
    rw [← sum_filter]
    simpa [pencil] using pencil_card h x
  have hcol (T : Finset Point) (ht : T ∈ lines) :
      (∑ x : Point, if x ∈ T then (1 : ℕ) else 0) = 12 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simpa using h.2.1 T ht
  have he : (∑ x : Point, ∑ T ∈ lines, if x ∈ T then (1 : ℕ) else 0) =
      ∑ T ∈ lines, ∑ x : Point, if x ∈ T then (1 : ℕ) else 0 := sum_comm
  rw [sum_congr rfl (fun x _ => hrow x), sum_congr rfl hcol] at he
  have hRows : (∑ _x : Point, (13 : ℕ)) = 144 * 13 := by simp [nsmul_eq_mul]
  have hCols : (∑ _T ∈ lines, (12 : ℕ)) = lines.card * 12 := by simp [nsmul_eq_mul]
  rw [hRows, hCols] at he
  omega

end Affine


section Projective

variable {N : Net} {lines : Finset (Finset Point)}

private def parallelSetoid (h : N.IsAffineCompletion lines) : Setoid {L // L ∈ lines} where
  r A B := A.1 = B.1 ∨ Disjoint A.1 B.1
  iseqv := by
    constructor
    · intro A
      exact Or.inl rfl
    · intro A B hh
      exact hh.elim (fun he => Or.inl he.symm) (fun hd => Or.inr hd.symm)
    · intro A B C r s
      rcases r with he | hd
      · change A.1 = C.1 ∨ Disjoint A.1 C.1
        rw [he]
        exact s
      rcases s with he | hs
      · change A.1 = C.1 ∨ Disjoint A.1 C.1
        rw [← he]
        exact Or.inr hd
      change A.1 = C.1 ∨ Disjoint A.1 C.1
      classical
      by_cases dis : Disjoint A.1 C.1
      · exact Or.inr dis
      · left
        have ex : ∃ x, x ∈ A.1 ∧ x ∈ C.1 := by
          by_contra hn
          exact dis (disjoint_left.mpr (fun x ha hc => hn ⟨x,ha,hc⟩))
        obtain ⟨x,ha,hc⟩ := ex
        have uniq := exists_unique_parallel_through h B.2 x
        exact uniq.unique ⟨A.2,ha,Or.inr hd⟩ ⟨C.2,hc,Or.inr hs.symm⟩

private noncomputable def parallelEquivPencil (h : N.IsAffineCompletion lines) (x : Point) :
    {L // L ∈ pencil lines x} ≃ Quotient (parallelSetoid h) := by
  let f (T : {L // L ∈ pencil lines x}) : Quotient (parallelSetoid h) :=
    Quotient.mk _ ⟨T.1,(mem_filter.mp T.2).1⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro A B he
    apply Subtype.ext
    have hh : A.1 = B.1 ∨ Disjoint A.1 B.1 := Quotient.exact he
    exact hh.elim id (fun hd => False.elim
      (disjoint_left.mp hd (mem_filter.mp A.2).2 (mem_filter.mp B.2).2))
  · intro d
    refine Quotient.inductionOn d (fun A => ?_)
    obtain ⟨B,⟨hB,hx,hp⟩,_⟩ := exists_unique_parallel_through h A.2 x
    exact ⟨⟨B,mem_filter.mpr ⟨hB,hx⟩⟩, Quotient.sound hp⟩

/-- Adjoin the thirteen directions as points at infinity. The full family has
157 lines of size thirteen and any two distinct lines meet exactly once.
The old affine lines and the line at infinity are identified in the result. -/
theorem projective_completion (h : N.IsAffineCompletion lines) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (F : Option {L // L ∈ lines} → Finset (Point ⊕ D)),
      Fintype.card D = 13 ∧ Fintype.card (Point ⊕ D) = 157 ∧
      Fintype.card (Option {L // L ∈ lines}) = 157 ∧
      (∀ a, (F a).card = 13) ∧
      (∀ a b, a ≠ b → ∃! p, p ∈ F a ∧ p ∈ F b) ∧
      (∀ p q, p ≠ q → ∃! a, p ∈ F a ∧ q ∈ F a) ∧
      (∀ p, Sum.inr p ∈ F none) ∧
      (∀ (L : {L // L ∈ lines}) p, Sum.inl p ∈ F (some L) ↔ p ∈ L.1) := by
  classical
  let D := Quotient (parallelSetoid h)
  letI : Fintype D := Fintype.ofEquiv _ (parallelEquivPencil h 0)
  letI : DecidableEq D := Classical.decEq _
  let left : Point ↪ Point ⊕ D := ⟨Sum.inl,Sum.inl_injective⟩
  let right : D ↪ Point ⊕ D := ⟨Sum.inr,Sum.inr_injective⟩
  let direction (T : {L // L ∈ lines}) : D := Quotient.mk _ T
  let F (a : Option {L // L ∈ lines}) : Finset (Point ⊕ D) :=
    match a with
    | none => univ.map right
    | some T => insert (Sum.inr (direction T)) (T.1.map left)
  have hD : Fintype.card D = 13 := by
    rw [← Fintype.card_congr (parallelEquivPencil h 0), Fintype.card_coe, pencil_card h]
  have hLeftNone (p : Point) : Sum.inl p ∉ F none := by
    intro hp
    obtain ⟨q,_,hq⟩ := mem_map.mp hp
    change Sum.inr q = Sum.inl p at hq
    cases hq
  have hRightNone (p : D) : Sum.inr p ∈ F none := mem_map.mpr ⟨p,mem_univ _,rfl⟩
  have hRight (T : {L // L ∈ lines}) (p : D) :
      Sum.inr p ∈ F (some T) ↔ p = direction T := by
    change Sum.inr p ∈ insert _ (T.1.map left) ↔ _
    rw [mem_insert, Sum.inr.injEq]
    constructor
    · rintro (he | hm)
      · exact he
      · obtain ⟨q,_,hq⟩ := mem_map.mp hm
        change Sum.inl q = Sum.inr p at hq
        cases hq
    · exact Or.inl
  have hLeft (T : {L // L ∈ lines}) (p : Point) :
      Sum.inl p ∈ F (some T) ↔ p ∈ T.1 := by
    constructor
    · intro hp
      rcases mem_insert.mp hp with he | hm
      · cases he
      · obtain ⟨q,hq,he⟩ := mem_map.mp hm
        exact Sum.inl.inj he ▸ hq
    · intro hp
      exact mem_insert_of_mem (mem_map.mpr ⟨p,hp,rfl⟩)
  refine ⟨D,inferInstance,inferInstance,F,hD, ?_, ?_, ?_, ?_, ?_, hRightNone,hLeft⟩
  · rw [Fintype.card_sum, hD]
    simp
  · simp [affine_line_count h]
  · intro a
    cases a with
    | none =>
      change (univ.map right).card = 13
      rw [card_map, card_univ, hD]
    | some T =>
      have hn : Sum.inr (direction T) ∉ T.1.map left := by
        intro hm
        obtain ⟨q,_,hq⟩ := mem_map.mp hm
        change Sum.inl q = Sum.inr (direction T) at hq
        cases hq
      change (insert (Sum.inr (direction T)) (T.1.map left)).card = 13
      rw [card_insert_of_notMem hn, card_map, h.2.1 _ T.2]
  · have mixed (T : {L // L ∈ lines}) : ∃! p, p ∈ F none ∧ p ∈ F (some T) := by
      refine ⟨Sum.inr (direction T), ⟨hRightNone _, (hRight T _).mpr rfl⟩, ?_⟩
      rintro (p | q) hp
      · exact False.elim (hLeftNone p hp.1)
      · exact congrArg Sum.inr ((hRight T q).mp hp.2)
    intro a b hn
    cases a with
    | none =>
      cases b with
      | none => exact False.elim (hn rfl)
      | some B => exact mixed B
    | some A =>
      cases b with
      | none => simpa only [and_comm] using mixed A
      | some B =>
        have hAB : A.1 ≠ B.1 := fun e => hn (congrArg some (Subtype.ext e))
        by_cases he : direction A = direction B
        · have hh : A.1 = B.1 ∨ Disjoint A.1 B.1 := Quotient.exact he
          have hd := hh.resolve_left hAB
          refine ⟨Sum.inr (direction A), ⟨(hRight A _).mpr rfl,(hRight B _).mpr he⟩,?_⟩
          rintro (p | q) hp
          · exact False.elim (disjoint_left.mp hd ((hLeft A p).mp hp.1) ((hLeft B p).mp hp.2))
          · exact congrArg Sum.inr ((hRight A q).mp hp.1)
        · have hd : ¬ Disjoint A.1 B.1 := fun hh => he (Quotient.sound (Or.inr hh))
          have ex : ∃ p, p ∈ A.1 ∧ p ∈ B.1 := by
            by_contra hNo
            exact hd (disjoint_left.mpr fun p ha hb => hNo ⟨p,ha,hb⟩)
          obtain ⟨p,ha,hb⟩ := ex
          refine ⟨Sum.inl p,⟨(hLeft A p).mpr ha,(hLeft B p).mpr hb⟩,?_⟩
          rintro (q | q) hq
          · congr 1
            by_contra hpq
            exact hAB (eq_of_two_points h A.2 B.2 hpq ((hLeft A q).mp hq.1) ha ((hLeft B q).mp hq.2) hb)
          · exact False.elim (he (((hRight A q).mp hq.1).symm.trans ((hRight B q).mp hq.2)))


  · have mixed (x : Point) (d : D) : ∃! l, Sum.inl x ∈ F l ∧ Sum.inr d ∈ F l := by
      let E := parallelEquivPencil h x
      let B := E.symm d
      let T : {L // L ∈ lines} := ⟨B.1,(mem_filter.mp B.2).1⟩
      have htd : direction T = d := E.apply_symm_apply d
      refine ⟨some T,⟨(hLeft T x).mpr (mem_filter.mp B.2).2,(hRight T d).mpr htd.symm⟩,?_⟩
      intro a ha
      cases a with
      | none => exact False.elim (hLeftNone x ha.1)
      | some A =>
        let R : {L // L ∈ pencil lines x} :=
          ⟨A.1,mem_filter.mpr ⟨A.2,(hLeft A x).mp ha.1⟩⟩
        have hr : E R = d := ((hRight A d).mp ha.2).symm
        have e : R = B := E.injective (hr.trans htd.symm)
        have he : R.1 = B.1 := congrArg (fun z : {L // L ∈ pencil lines x} => z.1) e
        exact congrArg some (Subtype.ext he)
    rintro (x | d) (y | e) hne
    · have hxy : x ≠ y := fun he => hne (congrArg Sum.inl he)
      obtain ⟨L,⟨hl,hx,hy⟩,hu⟩ := h.2.2 x y hxy
      let T : {L // L ∈ lines} := ⟨L,hl⟩
      refine ⟨some T,⟨(hLeft T x).mpr hx,(hLeft T y).mpr hy⟩,?_⟩
      intro a ha
      cases a with
      | none => exact False.elim (hLeftNone x ha.1)
      | some B =>
        exact congrArg some (Subtype.ext (hu B.1 ⟨B.2,(hLeft B x).mp ha.1,(hLeft B y).mp ha.2⟩))
    · exact mixed x e
    · simpa only [and_comm] using mixed y d
    · refine ⟨none,⟨hRightNone d,hRightNone e⟩,?_⟩
      intro a ha
      cases a with
      | none => rfl
      | some B =>
        exact False.elim (hne (congrArg Sum.inr (((hRight B d).mp ha.1).trans ((hRight B e).mp ha.2).symm)))

end Projective

end Net

end Order12.NineClass
