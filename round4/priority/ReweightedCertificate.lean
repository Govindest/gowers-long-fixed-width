import Mathlib

/-!
Two exact integer comparisons for type classes of the ten-point Gowers–Long seed.
The inequalities compare the factorial denominators after cross multiplication.
-/

namespace GowersLongReweighted

/-- Six heavy letters have multiplicity 40 and four light letters have multiplicity 20. -/
theorem type_class_length_320 :
    Nat.factorial 320 * (Nat.factorial 40)^10 * (Nat.factorial 20)^8 <
      (Nat.factorial 120)^2 * (Nat.factorial 80)^2 * (Nat.factorial 60)^8 := by
  decide +kernel

/-- Six heavy letters have multiplicity 45 and four light letters have multiplicity 25. -/
theorem type_class_length_370 :
    Nat.factorial 370 * (Nat.factorial 45)^12 * (Nat.factorial 25)^8 <
      (Nat.factorial 135)^2 * (Nat.factorial 50)^2 *
        (Nat.factorial 90)^2 * (Nat.factorial 70)^8 := by
  decide +kernel

#print axioms type_class_length_320
#print axioms type_class_length_370

end GowersLongReweighted
