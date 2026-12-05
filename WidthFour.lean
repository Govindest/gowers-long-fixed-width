module

public import WidthFourUpper
public import WidthFourLower

@[expose] public section

/-! Exact square-side and additive rectangular upper bounds at width four. -/

namespace GowersLongWidthFour

open Arxiv.«1609.08688» GowersLongWidthThree

/-- Additive upper bound for any width-four rectangle. -/
theorem widthFour_rectangular_upper (m n : ℕ) :
    rectangularMaximalLength 4 m n ≤ m+n := by
  unfold rectangularMaximalLength
  apply csSup_le
  · exact ⟨0, [], by simp [InRectangle], isIncreasing₂_nil, rfl⟩
  · rintro _ ⟨s, hr, hs, rfl⟩
    exact additive_upper_list hs hr

/-- Exact width-four extremum when the two other sides coincide. -/
theorem widthFour_exact (n : ℕ) :
    rectangularMaximalLength 4 n n = 2*n - n % 2 := by
  apply le_antisymm
  · unfold rectangularMaximalLength
    apply csSup_le
    · exact ⟨0, [], by simp [InRectangle], isIncreasing₂_nil, rfl⟩
    · rintro _ ⟨s, hr, hs, rfl⟩
      exact widthFour_upper_list hs hr
  · obtain ⟨s,hlen,hs,hr⟩ := widthFour_witness n
    unfold rectangularMaximalLength
    apply le_csSup
    · refine ⟨n+n, ?_⟩
      rintro _ ⟨t, ht, hin, rfl⟩
      exact additive_upper_list hin ht
    · exact ⟨s, hr, hs, hlen⟩

#print axioms widthFour_rectangular_upper
#print axioms widthFour_exact

end GowersLongWidthFour
