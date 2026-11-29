import Mathlib

/-! Rational-free counting lemmas for width-four incidence components. -/

namespace GowersLongRectangular

def Rectangular (m b c : ℕ) : Prop := m ^ 2 ≤ 4 * b * c

theorem rectangular_add {m n b c d e : ℕ}
    (hm : Rectangular m b c) (hn : Rectangular n d e) :
    Rectangular (m+n) (b+d) (c+e) := by
  unfold Rectangular at *
  zify at *
  have hprod : ((m : ℤ)*n)^2 ≤ 16*(b:ℤ)*c*d*e := by
    calc
      _ = (m:ℤ)^2 * (n:ℤ)^2 := by ring
      _ ≤ (4*(b:ℤ)*c) * (4*(d:ℤ)*e) :=
        mul_le_mul hm hn (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hsq : (16:ℤ)*b*c*d*e ≤ (2*((b:ℤ)*e+c*d))^2 := by
    nlinarith [sq_nonneg ((b:ℤ)*e-c*d)]
  have hterm : (m:ℤ)*n ≤ 2*((b:ℤ)*e+c*d) :=
    le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) (hprod.trans hsq)
  nlinarith only [hm,hn,hterm]

theorem rectangular_of_tree {m b c : ℕ} (hm : m+1=b+c)
    (hb : 1≤b) (hc : 1≤c) (hbc : b≤c+3) (hcb : c≤b+3) :
    Rectangular m b c := by
  unfold Rectangular
  zify at *
  wlog h : (b:ℤ) ≤ c generalizing b c
  · have hw := this (b := c) (c := b) (by omega) hc hb hcb hbc (by omega)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hw
  have hd1 : 0 ≤ (c:ℤ)-b := by omega
  have hd2 : 0 ≤ 3-((c:ℤ)-b) := by omega
  have hd3 : ((c:ℤ)-b-1)^2 ≤ 4 := by nlinarith [mul_nonneg (by omega : 0 ≤ (c:ℤ)-b+1) hd2]
  have heq : (m:ℤ)^2 - 4*b*c = ((c:ℤ)-b-1)^2 - 4*b := by rw [show (m:ℤ) = b+c-1 by omega]; ring
  omega

theorem rectangular_balanced {m b c : ℕ} (hbc : b=c) (hm : m≤b+c) :
    Rectangular m b c := by
  subst c
  unfold Rectangular
  calc
    m^2 ≤ (b+b)^2 := Nat.pow_le_pow_left hm _
    _ = _ := by ring

theorem rectangular_sum {ι : Type*} (s : Finset ι) (m b c : ι → ℕ)
    (h : ∀ i ∈ s, Rectangular (m i) (b i) (c i)) :
    Rectangular (∑ i ∈ s, m i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Rectangular]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact rectangular_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem rectangular_subbound {m b c d e : ℕ} (h : Rectangular m b c)
    (hb : b ≤ d) (hc : c ≤ e) : Rectangular m d e :=
  h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hb) hc)

#print axioms rectangular_add
#print axioms rectangular_of_tree
#print axioms rectangular_balanced
#print axioms rectangular_sum
#print axioms rectangular_subbound

end GowersLongRectangular
