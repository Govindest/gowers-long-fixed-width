import WidthFourBranch
import TreePatternBridge

/-! The width-four rectangular Gowers–Long inequality for the original strict order. -/

namespace GowersLongWidthFour

open GowersLongRectangular GowersLongWidthThree GowersLongTree
open GowersLongForbiddenTrees Arxiv.«1609.08688»

theorem connectedBranchBound_of_list {s : List (Fin 3 → ℕ)} {b c : ℕ}
    (hs : IsIncreasing₂ s) (hr : InRectangle 4 b c s) :
    ConnectedBranchBound s := by
  intro a _ ht _
  have hcond := conditions_of_list hs hr a
  apply sideBranchBound_of_noThree hcond
  intro v w u hv hw hu hvw hvu hwu
  exact no_three_branches ht.isAcyclic (occupied_no_adjacent_branches hcond)
    (noExtendedDoubleStar_occupied hs hr a) (noTripod124_occupied hs hr a)
    hv hw hu hvw hvu hwu (ht.connected v w) (ht.connected u v)

theorem widthFour_list_geometric {s : List (Fin 3 → ℕ)} {b c : ℕ}
    (hs : IsIncreasing₂ s) (hr : InRectangle 4 b c s) :
    s.length ^ 2 ≤ 4*b*c :=
  widthFour_list_geometric_of_branch hs hr (connectedBranchBound_of_list hs hr)

theorem widthFour_geometric (b c : ℕ) :
    rectangularMaximalLength 4 b c ^ 2 ≤ 4*b*c :=
  widthFour_geometric_of_branch (fun _ hs hr => connectedBranchBound_of_list hs hr)

#print axioms connectedBranchBound_of_list
#print axioms widthFour_list_geometric
#print axioms widthFour_geometric

end GowersLongWidthFour
