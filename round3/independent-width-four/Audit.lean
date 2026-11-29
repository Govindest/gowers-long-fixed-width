import WidthFour

open Arxiv.«1609.08688» GowersLongWidthThree GowersLongWidthFour

/-- The exact extremum is attained under the paper's strict two-coordinate order. -/
theorem width_four_attainment (n : ℕ) :
    (∃ s : List (Fin 3 → ℕ),
      InRectangle 4 n n s ∧ s.Pairwise lt₂ ∧
      s.length = rectangularMaximalLength 4 n n) ∧
    (∀ s : List (Fin 3 → ℕ),
      InRectangle 4 n n s → s.Pairwise lt₂ → s.length ≤ 2*n-n%2) := by
  refine ⟨?_, fun _ hBox hOrder => widthFour_upper_list hOrder hBox⟩
  obtain ⟨s, hLen, hOrder, hBox⟩ := widthFour_witness n
  exact ⟨s, hBox, hOrder, hLen.trans (widthFour_exact n).symm⟩

/-- At side zero, the bounds force the list to be empty. -/
theorem width_four_zero_iff (s : List (Fin 3 → ℕ)) :
    InRectangle 4 0 0 s ∧ IsIncreasing₂ s ↔ s = [] := by
  constructor
  · rintro ⟨hBox, hOrder⟩
    have h := widthFour_upper_list hOrder hBox
    exact List.length_eq_zero_iff.1 (by omega : s.length = 0)
  · rintro rfl
    simp [InRectangle]

theorem width_four_zero : rectangularMaximalLength 4 0 0 = 0 := by
  simpa using widthFour_exact 0

theorem width_four_one : rectangularMaximalLength 4 1 1 = 1 := by
  simpa using widthFour_exact 1

/-- The known cube-side-four example is a special case of the width theorem. -/
theorem width_four_cube_consistency : maximalLength 4 = 8 := by
  rw [← rectangular_eq_cube]
  simpa using widthFour_exact 4

#print axioms width_four_attainment
#print axioms width_four_zero_iff
#print axioms width_four_zero
#print axioms width_four_one
#print axioms width_four_cube_consistency
