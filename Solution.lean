module
public import WidthThreeUpper
public section
namespace GowersWidthThreePalomar
open GowersLongWidthThree

theorem width_three_exact (n : ℕ) :
    rectangularMaximalLength 3 n n = 8 * n / 5 :=
  GowersLongWidthThree.widthThree_exact n
end GowersWidthThreePalomar

#print axioms GowersWidthThreePalomar.width_three_exact
