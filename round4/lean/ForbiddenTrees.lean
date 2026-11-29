import Mathlib

/-!
Finite exclusions for width-four incidence trees. The search uses only
pairwise majority comparability and absence of directed majority triangles.
-/

namespace GowersLongForbiddenTrees

abbrev Point := ℕ × ℕ × ℕ
abbrev Cell := ℕ × ℕ

def ahead (a b : Point) : Bool :=
  let ax := Nat.blt a.1 b.1
  let ay := Nat.blt a.2.1 b.2.1
  let az := Nat.blt a.2.2 b.2.2
  (ax && ay) || (ax && az) || (ay && az)

def compatible (p : Point) (ps : List Point) : Bool :=
  ps.all (fun q => ahead p q || ahead q p) &&
  ps.all (fun q => ps.all (fun r => !(ahead p q && ahead q r && ahead r p)))

def hasLabels (rows cols : List ℕ) : List Cell → List Point → Bool
  | [], _ => true
  | (y,z) :: es, ps => (List.range 4).any (fun x =>
      let p := (x, rows[y]?.getD 0, cols[z]?.getD 0)
      compatible p ps && hasLabels rows cols es (p :: ps))

def hasRanks (b c : ℕ) (es : List Cell) : Bool :=
  (List.range b).permutations'.any (fun rows =>
    (List.range c).permutations'.any (fun cols => hasLabels rows cols es []))

def HasOrderedLabels (rows cols : List ℕ) : List Cell → List Point → Prop
  | [], _ => True
  | (y,z) :: es, ps =>
    ∃ x < 4, let p := (x, rows[y]?.getD 0, cols[z]?.getD 0)
      (∀ q ∈ ps, ahead p q = true ∨ ahead q p = true) ∧
      (∀ q ∈ ps, ∀ r ∈ ps, ahead p q = true → ahead q r = true → ahead r p = false) ∧
      HasOrderedLabels rows cols es (p :: ps)

theorem hasLabels_complete (rows cols : List ℕ) (es : List Cell) (ps : List Point)
    (h : HasOrderedLabels rows cols es ps) : hasLabels rows cols es ps = true := by
  induction es generalizing ps with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨y,z⟩ := e
    obtain ⟨x,hx,hcmp,htri,hrec⟩ := h
    simp only [hasLabels, List.any_eq_true]
    refine ⟨x, List.mem_range.2 hx, (Bool.and_eq_true ..).mpr ⟨?_,ih _ hrec⟩⟩
    simp only [compatible, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true']
    exact ⟨hcmp, fun q hq r hr => by
      rcases Bool.eq_false_or_eq_true (ahead (x, rows[y]?.getD 0, cols[z]?.getD 0) q) with h | h
      · rcases Bool.eq_false_or_eq_true (ahead q r) with h' | h'
        · simp [h,h',htri q hq r hr h h']
        · simp [h']
      · simp [h]⟩

theorem hasRanks_complete {b c : ℕ} {es : List Cell} {rows cols : List ℕ}
    (hy : rows.Perm (List.range b)) (hz : cols.Perm (List.range c))
    (h : HasOrderedLabels rows cols es []) : hasRanks b c es = true := by
  simp only [hasRanks, List.any_eq_true]
  exact ⟨rows, List.mem_permutations'.2 hy, cols, List.mem_permutations'.2 hz,
    hasLabels_complete rows cols es [] h⟩

def t124 : List Cell := [(0,0),(0,1),(1,1),(0,2),(2,2),(2,3),(3,3)]
def p2plus : List Cell := [(0,0),(1,0),(0,1),(0,2),(2,2),(1,3),(1,4)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem t124_false : hasRanks 4 4 t124 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2plus_false : hasRanks 3 5 p2plus = false := by decide +kernel

#print axioms hasRanks_complete
#print axioms t124_false
#print axioms p2plus_false

end GowersLongForbiddenTrees
