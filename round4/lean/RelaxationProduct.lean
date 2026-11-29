import RelaxedSeed

/-! Lexicographic comparison and the numerical product-closure table. -/

namespace GowersLongRelaxation

def packRank (radix x y : ℕ) : ℕ := x*radix+y

def packPoint (radix : ℕ) (p q : Triple) : Triple :=
  (packRank radix p.1 q.1,
   packRank radix p.2.1 q.2.1,
   packRank radix p.2.2 q.2.2)

theorem packRank_strict_of_outer {n a b a' b' : ℕ}
    (ha : a<a') (hb : b<n) : packRank n a b < packRank n a' b' := by
  unfold packRank
  have ht := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at ht
  omega

theorem packRank_inj_of_bounded {n a b a' b' : ℕ} (hb : b<n) (hb' : b'<n)
    (h : packRank n a b = packRank n a' b') : a=a' ∧ b=b' := by
  have he : a = a' := by
    rcases lt_trichotomy a a' with hlt | he | hgt
    · exact False.elim ((packRank_strict_of_outer hlt hb).ne h)
    · exact he
    · exact False.elim ((packRank_strict_of_outer hgt hb').ne h.symm)
  subst a'
  exact ⟨rfl, Nat.add_left_cancel h⟩

theorem less₂_pack_of_outer {n : ℕ} {p p' q q' : Triple} (hp : less₂ p p')
    (hq : q.1<n ∧ q.2.1<n ∧ q.2.2<n) :
    less₂ (packPoint n p q) (packPoint n p' q') := by
  rcases hp with h | h | h
  · exact Or.inl ⟨packRank_strict_of_outer h.1 hq.1, packRank_strict_of_outer h.2 hq.2.1⟩
  · exact Or.inr (Or.inl ⟨packRank_strict_of_outer h.1 hq.1,
      packRank_strict_of_outer h.2 hq.2.2⟩)
  · exact Or.inr (Or.inr ⟨packRank_strict_of_outer h.1 hq.2.1,
      packRank_strict_of_outer h.2 hq.2.2⟩)

theorem less₂_pack_of_inner {n : ℕ} {p q q' : Triple} (hq : less₂ q q') :
    less₂ (packPoint n p q) (packPoint n p q') := by
  simpa only [less₂, packPoint, packRank, Nat.add_lt_add_iff_left] using hq

theorem comparable_pack {n : ℕ} {p p' q q' : Triple}
    (hc : p = p' ∨ less₂ p p' ∨ less₂ p' p)
    (hc' : q = q' ∨ less₂ q q' ∨ less₂ q' q)
    (hq : q.1<n ∧ q.2.1<n ∧ q.2.2<n)
    (hq' : q'.1<n ∧ q'.2.1<n ∧ q'.2.2<n) :
    packPoint n p q = packPoint n p' q' ∨
      less₂ (packPoint n p q) (packPoint n p' q') ∨
      less₂ (packPoint n p' q') (packPoint n p q) := by
  rcases hc with rfl | h | h
  · rcases hc' with rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (less₂_pack_of_inner h))
    · exact Or.inr (Or.inr (less₂_pack_of_inner h))
  · exact Or.inr (Or.inl (less₂_pack_of_outer h hq))
  · exact Or.inr (Or.inr (less₂_pack_of_outer h hq'))

def supportMinimum : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | _ => 11

def overlapAllowance (sizes : List ℕ) : ℕ :=
  match sizes.filter (fun s => 2 ≤ s) with
  | [a,b] => min a b - 1
  | [_,_,_] => 2
  | _ => 0

def productSupportBound (sizes : List ℕ) : ℕ :=
  supportMinimum sizes.length +
    (sizes.map (fun s => supportMinimum s - 3)).sum - overlapAllowance sizes

def smallCompositions : ℕ → List (List ℕ)
  | 0 => [[]]
  | fuel + 1 => [] :: ((List.range (fuel+1)).flatMap (fun i =>
      (smallCompositions fuel).filterMap (fun tail =>
        if i+1+tail.sum ≤ fuel+1 then some ((i+1)::tail) else none)))

theorem composition_mem (fuel : ℕ) (sizes : List ℕ)
    (hp : ∀ s ∈ sizes, 0 < s) (hs : sizes.sum ≤ fuel) :
    sizes ∈ smallCompositions fuel := by
  induction fuel generalizing sizes with
  | zero =>
    cases sizes with
    | nil => simp [smallCompositions]
    | cons a as =>
      have := hp a (List.mem_cons_self)
      simp only [List.sum_cons] at hs
      omega
  | succ fuel ih =>
    cases sizes with
    | nil => simp [smallCompositions]
    | cons a as =>
      have ha := hp a (List.mem_cons_self)
      have htail : as.sum ≤ fuel := by simp only [List.sum_cons] at hs; omega
      have hr := ih as (fun s h => hp s (List.mem_cons_of_mem a h)) htail
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      simp only [smallCompositions, List.mem_cons, List.mem_flatMap]
      right
      refine ⟨i, List.mem_range.mpr ?_, List.mem_filterMap.mpr ⟨as,hr,?_⟩⟩
      · simp only [List.sum_cons] at hs
        omega
      · have hh : i+1+as.sum ≤ fuel+1 := hs
        simp [hh]

theorem product_support_table :
    (smallCompositions 6).all
      (fun sizes => supportMinimum sizes.sum ≤ productSupportBound sizes) = true := by
  decide +kernel

theorem product_support_arithmetic (sizes : List ℕ)
    (hp : ∀ s ∈ sizes, 0 < s) (hs : sizes.sum ≤ 6) :
    supportMinimum sizes.sum ≤ productSupportBound sizes := by
  have h := List.all_eq_true.mp product_support_table sizes (composition_mem 6 sizes hp hs)
  exact of_decide_eq_true h

#print axioms comparable_pack
#print axioms product_support_table
#print axioms product_support_arithmetic

end GowersLongRelaxation
