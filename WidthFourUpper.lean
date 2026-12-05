module

public import WidthFourAdditive
public import WidthFourCore

@[expose] public section

/-! Realize the finite row and column fibers as an incidence core of points. -/

namespace GowersLongWidthFour

open Arxiv.«1609.08688» GowersLongWidthFourDescent Finset
open GowersLongWidthThree (InRectangle)

variable {s : List (Fin 3 → ℕ)}

private def pointOf (s : List (Fin 3 → ℕ)) (i : Fin s.length) : Point :=
  ⟨Coord s 0 i, Coord s 1 i, Coord s 2 i⟩

private lemma pointOf_inj (hs : IsIncreasing₂ s) : Function.Injective (pointOf s) := by
  intro i j hij
  classical
  by_contra hn
  have h₁ := congrArg Point.x hij
  have h₂ := congrArg Point.y hij
  have h₃ := congrArg Point.z hij
  change Coord s 0 i = Coord s 0 j at h₁
  change Coord s 1 i = Coord s 1 j at h₂
  change Coord s 2 i = Coord s 2 j at h₃
  rcases lt_or_gt_of_ne hn with he | he
  · have h := (majority_iff_lt₂ s i j).2 (List.pairwise_iff_get.1 hs i j he)
    unfold Majority at h
    omega
  · have h := (majority_iff_lt₂ s j i).2 (List.pairwise_iff_get.1 hs j i he)
    unfold Majority at h
    omega

private def pointSet (s : List (Fin 3 → ℕ)) (b : Finset (Fin s.length)) : Set Point :=
  pointOf s '' (↑b : Set (Fin s.length))

private lemma exists_point_mate (hs : IsIncreasing₂ s) (b : Finset (Fin s.length))
    (projection : Point → ℕ)
    (hr : ∀ i ∈ b, (fiber b (projection ∘ pointOf s) i).card = 2)
    {p : Point} (hp : p ∈ pointSet s b) :
    ∃ q ∈ pointSet s b, q ≠ p ∧ projection q = projection p := by
  obtain ⟨i,hi,rfl⟩ := hp
  obtain ⟨j,hj,hji,hjP⟩ := fiber_other (projection ∘ pointOf s) hi (hr i hi).ge
  exact ⟨pointOf s j,⟨j,hj,rfl⟩,fun h => hji (pointOf_inj hs h),hjP⟩

private noncomputable def pointMate (s : List (Fin 3 → ℕ)) (b : Finset (Fin s.length))
    (projection : Point → ℕ) (p : Point) : Point := by
  classical
  exact if h : ∃ q ∈ pointSet s b, q ≠ p ∧ projection q = projection p
    then Classical.choose h else p

private lemma pointMate_spec (hs : IsIncreasing₂ s) (b : Finset (Fin s.length))
    (projection : Point → ℕ)
    (hr : ∀ i ∈ b, (fiber b (projection ∘ pointOf s) i).card = 2)
    {p : Point} (hp : p ∈ pointSet s b) :
    pointMate s b projection p ∈ pointSet s b ∧
      pointMate s b projection p ≠ p ∧ projection (pointMate s b projection p) = projection p := by
  classical
  have h := exists_point_mate hs b projection hr hp
  unfold pointMate
  rw [dif_pos h]
  exact Classical.choose_spec h

private lemma pointMate_only (hs : IsIncreasing₂ s) (b : Finset (Fin s.length))
    (projection : Point → ℕ)
    (hr : ∀ i ∈ b, (fiber b (projection ∘ pointOf s) i).card = 2)
    {p q : Point} (hp : p ∈ pointSet s b) (hq : q ∈ pointSet s b) (he : projection q = projection p) :
    q = p ∨ q = pointMate s b projection p := by
  by_cases hn : q = p
  · exact Or.inl hn
  · right
    obtain ⟨hm,hmne,hmproj⟩ := pointMate_spec hs b projection hr hp
    obtain ⟨i,hi,hip⟩ := hp
    obtain ⟨j,hj,hjq⟩ := hq
    obtain ⟨k,hk,hkm⟩ := hm
    have hji : j ≠ i := fun he => hn (hjq.symm.trans (he ▸ hip))
    have hki : k ≠ i := fun he => hmne (hkm.symm.trans (he ▸ hip))
    have hjp : (projection ∘ pointOf s) j = (projection ∘ pointOf s) i := by
      simpa [Function.comp_def,hjq,hip] using he
    have hkp : (projection ∘ pointOf s) k = (projection ∘ pointOf s) i := by
      simpa [Function.comp_def,hkm,hip] using hmproj
    have hjk := mate_unique (projection ∘ pointOf s) hi hj hk hji hki hjp hkp (hr i hi)
    exact hjq.symm.trans (hjk ▸ hkm)

private lemma pointMate_invol (hs : IsIncreasing₂ s) (b : Finset (Fin s.length))
    (projection : Point → ℕ)
    (hr : ∀ i ∈ b, (fiber b (projection ∘ pointOf s) i).card = 2)
    {p : Point} (hp : p ∈ pointSet s b) :
    pointMate s b projection (pointMate s b projection p) = p := by
  obtain ⟨hm,hn,hp'⟩ := pointMate_spec hs b projection hr hp
  exact ((pointMate_only hs b projection hr hm hp hp'.symm).resolve_left hn.symm).symm

private noncomputable def coreOf {m n : ℕ} (hs : IsIncreasing₂ s) (hr : InRectangle 4 m n s)
    (b : Finset (Fin s.length)) (hreg : TwoRegular b (Coord s 1) (Coord s 2)) : Core where
  s := pointSet s b
  row := pointMate s b Point.y
  col := pointMate s b Point.z
  width p hp := by
    obtain ⟨i,hi,rfl⟩ := hp
    exact (hr _ (List.get_mem _ _)).1
  cmp p hp q hq hne := by
    obtain ⟨i,hi,rfl⟩ := hp
    obtain ⟨j,hj,rfl⟩ := hq
    have hne' : i ≠ j := fun he => hne (congrArg (pointOf s) he)
    rcases lt_or_gt_of_ne hne' with hij | hji
    · exact Or.inl ((majority_iff_lt₂ s i j).2 (List.pairwise_iff_get.1 hs i j hij))
    · exact Or.inr ((majority_iff_lt₂ s j i).2 (List.pairwise_iff_get.1 hs j i hji))
  tri p hp q hq r hr h₁ h₂ h₃ := by
    obtain ⟨i,hi,rfl⟩ := hp
    obtain ⟨j,hj,rfl⟩ := hq
    obtain ⟨k,hk,rfl⟩ := hr
    exact no_triangle_of_list hs b i hi j hj k hk h₁ h₂ h₃
  row_mem p hp := (pointMate_spec hs b Point.y hreg.1 hp).1
  col_mem p hp := (pointMate_spec hs b Point.z hreg.2 hp).1
  row_ne p hp := (pointMate_spec hs b Point.y hreg.1 hp).2.1
  col_ne p hp := (pointMate_spec hs b Point.z hreg.2 hp).2.1
  row_y p hp := (pointMate_spec hs b Point.y hreg.1 hp).2.2
  col_z p hp := (pointMate_spec hs b Point.z hreg.2 hp).2.2
  row_invol p hp := pointMate_invol hs b Point.y hreg.1 hp
  col_invol p hp := pointMate_invol hs b Point.z hreg.2 hp
  row_only p hp q hq hj := pointMate_only hs b Point.y hreg.1 hp hq hj
  col_only p hp q hq hj := pointMate_only hs b Point.z hreg.2 hp hq hj

theorem noExceptional_of_core {m n : ℕ} (hs : IsIncreasing₂ s) (hr : InRectangle 4 m n s)
    (b : Finset (Fin s.length)) (hreg : TwoRegular b (Coord s 1) (Coord s 2)) :
    NoExceptional b (Coord s 0) (Coord s 1) (Coord s 2) := by
  intro i hi j hj k hk hji hki hjy hkz hmixj hmixk
  let D := coreOf hs hr b hreg
  let p := pointOf s i
  let q := pointOf s j
  let r := pointOf s k
  have hp : p ∈ D.s := ⟨i,hi,rfl⟩
  have hq : q ∈ D.s := ⟨j,hj,rfl⟩
  have hR : r ∈ D.s := ⟨k,hk,rfl⟩
  have hrow := (D.row_only p hp q hq hjy).resolve_left (fun he => hji (pointOf_inj hs he))
  have hcol := (D.col_only p hp r hR hkz).resolve_left (fun he => hki (pointOf_inj hs he))
  apply D.no_exceptional hp
  unfold Core.Exceptional
  rw [← hrow, ← hcol]
  change ¬(Coord s 0 i ≤ 2 ↔ Coord s 0 j ≤ 2) ∧ ¬(Coord s 0 i ≤ 2 ↔ Coord s 0 k ≤ 2)
  simp only [Mixed] at hmixj hmixk
  omega

#print axioms noExceptional_of_core

/-- Sharp square-side upper bound for every width-four list in the original order. -/
theorem widthFour_upper_list {n : ℕ} (hs : IsIncreasing₂ s) (hr : InRectangle 4 n n s) :
    s.length ≤ 2*n - n % 2 :=
  widthFour_upper_list_of_noExceptional hs hr (noExceptional_of_core hs hr)

#print axioms widthFour_upper_list

end GowersLongWidthFour
