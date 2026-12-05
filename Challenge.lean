module
public import Mathlib

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! The two-increasing definitions are excerpted from Formal Conjectures at
commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The rectangle definitions
are reproduced from the companion proof module. -/

@[expose] public section
namespace Arxiv.«1609.08688»

def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

def IsIncreasing₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise lt₂

end Arxiv.«1609.08688»

namespace GowersLongWidthThree
open Arxiv.«1609.08688»

-- Keep the numerical Fin index proof shared with the proof module.
abbrev Point := ℕ × ℕ × ℕ
def point (a : Fin 3 → ℕ) : Point := (a 0, a 1, a 2)

def InRectangle (a b c : ℕ) (s : List (Fin 3 → ℕ)) : Prop :=
  ∀ v ∈ s, v 0 ∈ Set.Icc 1 a ∧ v 1 ∈ Set.Icc 1 b ∧ v 2 ∈ Set.Icc 1 c

/-- Rectangular analogue of `Arxiv.«1609.08688».maximalLength`. -/
noncomputable def rectangularMaximalLength (a b c : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : InRectangle a b c s) (_ : IsIncreasing₂ s) }

end GowersLongWidthThree
public section
namespace GowersWidthFourPalomar
open GowersLongWidthThree

theorem width_four_exact (n : ℕ) :
    rectangularMaximalLength 4 n n = 2*n - n % 2 := by sorry

theorem width_four_rectangular_upper (m n : ℕ) :
    rectangularMaximalLength 4 m n ≤ m+n := by sorry
end GowersWidthFourPalomar
