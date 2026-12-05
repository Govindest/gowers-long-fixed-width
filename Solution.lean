module
public import WidthFour
public section
namespace GowersWidthFourPalomar
open GowersLongWidthThree

theorem width_four_exact (n : ℕ) :
    rectangularMaximalLength 4 n n = 2*n - n % 2 :=
  GowersLongWidthFour.widthFour_exact n

theorem width_four_rectangular_upper (m n : ℕ) :
    rectangularMaximalLength 4 m n ≤ m+n :=
  GowersLongWidthFour.widthFour_rectangular_upper m n
end GowersWidthFourPalomar

#print axioms GowersWidthFourPalomar.width_four_exact
#print axioms GowersWidthFourPalomar.width_four_rectangular_upper
