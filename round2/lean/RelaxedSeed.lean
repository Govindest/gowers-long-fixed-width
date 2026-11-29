import Mathlib

/-!
The 2-comparable cycle in the width-four priority audit.
These finite facts are for the relaxed hypergraph model.
-/
namespace GowersLongRelaxation

abbrev Triple := ℕ × ℕ × ℕ

def cycle : Finset Triple :=
  {(1,1,1),(2,1,3),(4,2,3),(1,2,2),(3,5,2),
   (4,5,5),(2,3,5),(1,3,4),(4,4,4),(3,4,1)}

def supportSize (s : Finset Triple) : ℕ :=
  (s.image Prod.fst).card + (s.image fun v => v.2.1).card +
    (s.image fun v => v.2.2).card

def less₂ (a b : Triple) : Prop :=
  (a.1 < b.1 ∧ a.2.1 < b.2.1) ∨
  (a.1 < b.1 ∧ a.2.2 < b.2.2) ∨
  (a.2.1 < b.2.1 ∧ a.2.2 < b.2.2)

instance (a b : Triple) : Decidable (less₂ a b) := by
  unfold less₂
  infer_instance

theorem pairwise_comparable :
    ∀ a ∈ cycle, ∀ b ∈ cycle, a = b ∨ less₂ a b ∨ less₂ b a := by
  decide +kernel

theorem has_directed_triangle :
    less₂ (1,3,4) (3,4,1) ∧ less₂ (3,4,1) (4,2,3) ∧ less₂ (4,2,3) (1,3,4) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subset_support_sizes :
    ∀ s ∈ cycle.powerset,
      (s.card = 2 → 5 ≤ supportSize s) ∧
      (s.card = 3 → 7 ≤ supportSize s) ∧
      (s.card = 4 → 8 ≤ supportSize s) ∧
      (s.card = 5 → 10 ≤ supportSize s) ∧
      (s.card = 6 → 11 ≤ supportSize s) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The denominator-cleared length-900 type-class comparison. -/
theorem type_class_arithmetic :
    Nat.factorial 900 * (Nat.factorial 90)^20 <
      (Nat.factorial 180)^12 * (Nat.factorial 270)^2 := by
  decide +kernel

#print axioms pairwise_comparable
#print axioms has_directed_triangle
#print axioms subset_support_sizes
#print axioms type_class_arithmetic
end GowersLongRelaxation
