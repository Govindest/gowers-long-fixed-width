import ComponentHandshake

/-! Connect the graph reduction to the exact extremum over chronological lists. -/

namespace GowersLongWidthFour

open GowersLongRectangular GowersLongWidthThree Arxiv.«1609.08688»
open SimpleGraph

def ConnectedBranchBound (s : List (Fin 3 → ℕ)) : Prop :=
  ∀ a : Finset (Fin s.length), a.Nonempty → (occupiedGraph a (Coord s 1) (Coord s 2)).IsTree →
    (∀ v : OccupiedRank a (Coord s 1) (Coord s 2),
      ((incidenceGraph a (Coord s 1) (Coord s 2)).neighborSet v.val).ncard ≤ 3) →
    sideBranchBound a (Coord s 1) ∧ sideBranchBound a (Coord s 2)

theorem widthFour_list_geometric_of_branch {s : List (Fin 3 → ℕ)} {b c : ℕ}
    (hs : IsIncreasing₂ s) (hr : InRectangle 4 b c s)
    (hb : ConnectedBranchBound s) :
    Rectangular s.length b c := by
  classical
  let a : Finset (Fin s.length) := Finset.univ
  have h := rectangular_of_subcubic_branch_bound (conditions_of_list hs hr a)
    (coresIsolated_of_list hs hr a) (fun q _ => hb q)
  change Rectangular a.card (a.image (Coord s 1)).card (a.image (Coord s 2)).card at h
  have hY : a.image (Coord s 1) ⊆ Finset.Icc 1 b := by
    intro r hr'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr'
    exact Finset.mem_Icc.mpr (hr _ (List.get_mem _ _)).2.1
  have hZ : a.image (Coord s 2) ⊆ Finset.Icc 1 c := by
    intro r hr'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr'
    exact Finset.mem_Icc.mpr (hr _ (List.get_mem _ _)).2.2
  have hY' : (a.image (Coord s 1)).card ≤ b := by
    simpa [Nat.card_Icc] using Finset.card_le_card hY
  have hZ' : (a.image (Coord s 2)).card ≤ c := by
    simpa [Nat.card_Icc] using Finset.card_le_card hZ
  simpa [a] using rectangular_subbound h hY' hZ'

theorem widthFour_geometric_of_branch {b c : ℕ}
    (hb : ∀ s : List (Fin 3 → ℕ), IsIncreasing₂ s → InRectangle 4 b c s → ConnectedBranchBound s) :
    rectangularMaximalLength 4 b c ^ 2 ≤ 4*b*c := by
  unfold rectangularMaximalLength
  set lens : Set ℕ := { List.length s | (s) (_ : InRectangle 4 b c s) (_ : IsIncreasing₂ s) }
  have hne : lens.Nonempty := ⟨0, [], by simp [InRectangle], isIncreasing₂_nil, rfl⟩
  have hbd : BddAbove lens := by
    refine ⟨b+c, ?_⟩
    rintro _ ⟨s,hr,hs,rfl⟩
    exact additive_upper_list hs hr
  obtain ⟨s,hr,hs,hlen⟩ := Nat.sSup_mem hne hbd
  change sSup lens ^ 2 ≤ 4*b*c
  rw [← hlen]
  exact widthFour_list_geometric_of_branch hs hr (hb s hs hr)

#print axioms widthFour_list_geometric_of_branch
#print axioms widthFour_geometric_of_branch

end GowersLongWidthFour
