import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

/-! Exact-length lower witnesses for equal last-coordinate capacities and first width three. -/

namespace GowersLongWidthThree
open Arxiv.«1609.08688»

abbrev Point := ℕ × ℕ × ℕ

private def x (p : Point) := p.1
private def y (p : Point) := p.2.1
private def z (p : Point) := p.2.2

private def vec (p : Point) : Fin 3 → ℕ := ![x p, y p, z p]

private def Ahead (p q : Point) : Prop :=
  (x p < x q ∧ y p < y q) ∨ (x p < x q ∧ z p < z q) ∨ (y p < y q ∧ z p < z q)

private instance (p q : Point) : Decidable (Ahead p q) := inferInstanceAs <|
  Decidable ((_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _))

private theorem ahead_vec (p q : Point) : Ahead p q ↔ lt₂ (vec p) (vec q) := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0, 1, by decide, h⟩
    · exact ⟨0, 2, by decide, h⟩
    · exact ⟨1, 2, by decide, h⟩
  · rintro ⟨i, j, hne, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp_all [vec, Ahead]

private def InBox (n : ℕ) (p : Point) : Prop :=
  (1 ≤ x p ∧ x p ≤ 3) ∧ (1 ≤ y p ∧ y p ≤ n) ∧ (1 ≤ z p ∧ z p ≤ n)

private instance (n : ℕ) (p : Point) : Decidable (InBox n p) := inferInstanceAs <|
  Decidable ((_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _))

private def shift (n : ℕ) (p : Point) : Point := (x p, y p + n, z p + n)

private theorem shift_ahead (n : ℕ) (p q : Point) :
    Ahead (shift n p) (shift n q) ↔ Ahead p q := by
  simp [Ahead, shift, x, y, z]

private theorem shift_box {n : ℕ} (k : ℕ) {p : Point} (h : InBox n p) :
    InBox (k + n) (shift k p) := by
  obtain ⟨hx, ⟨hy₁, hy₂⟩, hz₁, hz₂⟩ := h
  change _ ∧ (1 ≤ y p + k ∧ y p + k ≤ k+n) ∧ (1 ≤ z p + k ∧ z p + k ≤ k+n)
  exact ⟨hx, ⟨by omega, by omega⟩, by omega, by omega⟩

private theorem separated (n m : ℕ) {p q : Point}
    (hp : InBox n p) (hq : InBox m q) : Ahead p (shift n q) := by
  obtain ⟨_, ⟨_, hyp⟩, _, hzp⟩ := hp
  obtain ⟨_, ⟨hyq, _⟩, hzq, _⟩ := hq
  apply Or.inr ∘ Or.inr
  change y p < y q + n ∧ z p < z q + n
  omega

-- Two transposed four-point blocks, with disjoint successive intervals on both axes.
private def block : List Point :=
  [(1,1,1),(1,2,2),(2,1,3),(3,2,3), (1,3,4),(1,4,5),(2,5,4),(3,5,5)]

-- The five possible remainders, including the three-point path and transposed block at r=4.
private def tail : ℕ → List Point
  | 0 => []
  | 1 => [(1,1,1)]
  | 2 => [(1,1,1),(2,1,2),(3,2,2)]
  | 3 => [(1,1,1),(1,2,2),(2,1,3),(3,2,3)]
  | _ => [(1,1,1),(2,1,2),(3,1,3),(1,2,4),(2,3,4),(3,4,4)]

private theorem block_correct : block.Pairwise Ahead ∧ ∀ p ∈ block, InBox 5 p := by
  decide

private theorem tail_correct (r : ℕ) (hr : r < 5) :
    (tail r).length = 8 * r / 5 ∧ (tail r).Pairwise Ahead ∧ ∀ p ∈ tail r, InBox r p := by
  interval_cases r <;> decide

private def pack (r : ℕ) : ℕ → List Point
  | 0 => tail r
  | q+1 => block ++ (pack r q).map (shift 5)

private theorem pack_correct {r : ℕ} (hr : r < 5) (q : ℕ) :
    (pack r q).length = 8 * q + 8 * r / 5 ∧ (pack r q).Pairwise Ahead ∧
      ∀ p ∈ pack r q, InBox (5 * q + r) p := by
  induction q with
  | zero => simpa [pack] using tail_correct r hr
  | succ q ih =>
    obtain ⟨hlen, hp, hb⟩ := ih
    rw [pack]
    refine ⟨by simp [block, hlen]; omega, ?_, ?_⟩
    · rw [List.pairwise_append, List.pairwise_map]
      refine ⟨block_correct.1, hp.imp ?_, ?_⟩
      · intro a b hab
        exact (shift_ahead 5 a b).2 hab
      · intro a ha b h_b
        obtain ⟨b', h_b', rfl⟩ := List.mem_map.1 h_b
        exact separated 5 (5*q+r) (block_correct.2 a ha) (hb b' h_b')
    · intro p h
      have hn : 5 + (5 * q + r) = 5 * (q + 1) + r := by omega
      rw [← hn]
      rcases List.mem_append.1 h with h | h
      · obtain ⟨hx, ⟨hy₁, hy₂⟩, hz₁, hz₂⟩ := block_correct.2 p h
        exact ⟨hx, ⟨hy₁, by omega⟩, hz₁, by omega⟩
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 h
        exact shift_box 5 (hb p' hp')

/-- A `2`-increasing list of optimal candidate length, in the original `lt₂` order,
    in `[3] × [n] × [n]` for every natural `n`. -/
theorem widthThree_witness (n : ℕ) :
    ∃ s : List (Fin 3 → ℕ), s.length = 8*n/5 ∧ IsIncreasing₂ s ∧
      ∀ a ∈ s, (a 0 ∈ Set.Icc 1 3) ∧ (a 1 ∈ Set.Icc 1 n) ∧ (a 2 ∈ Set.Icc 1 n) := by
  obtain ⟨hlen, hp, hb⟩ := pack_correct (Nat.mod_lt n (by decide : 0 < 5)) (n/5)
  refine ⟨(pack (n%5) (n/5)).map vec, ?_, ?_, ?_⟩
  · rw [List.length_map, hlen]
    omega
  · unfold IsIncreasing₂
    rw [List.pairwise_map]
    exact hp.imp (fun {p q} h => (ahead_vec p q).1 h)
  · intro a ha
    obtain ⟨p, h_p, rfl⟩ := List.mem_map.1 ha
    have hn : 5*(n/5)+n%5 = n := by omega
    simpa [vec, InBox, hn] using hb p h_p

#print axioms widthThree_witness

private def Comparable₂ (p q : Point) : Prop := Ahead p q ∨ Ahead q p

private theorem comp_of_ytie {p q : Point} (h : Comparable₂ p q) (heq : y p = y q) :
    (x p < x q ∧ z p < z q) ∨ (x q < x p ∧ z q < z p) := by
  simpa [Comparable₂, Ahead, heq] using h

private theorem comp_of_ztie {p q : Point} (h : Comparable₂ p q) (heq : z p = z q) :
    (x p < x q ∧ y p < y q) ∨ (x q < x p ∧ y q < y p) := by
  simpa [Comparable₂, Ahead, heq] using h

private theorem comp_of_xtie {p q : Point} (h : Comparable₂ p q) (heq : x p = x q) :
    (y p < y q ∧ z p < z q) ∨ (y q < y p ∧ z q < z p) := by
  simpa [Comparable₂, Ahead, heq] using h

private theorem distinct_x_of_alternating {a b c : Point}
    (hab : Comparable₂ a b) (hbc : Comparable₂ b c) (hac : Comparable₂ a c)
    (hy : y a = y b) (hz : z b = z c) : x a ≠ x c := by
  intro hx
  rcases comp_of_ytie hab hy with s | s <;>
    rcases comp_of_ztie hbc hz with t | t <;>
    rcases comp_of_xtie hac hx with u | u <;>
    obtain ⟨_, _⟩ := s <;> obtain ⟨_, _⟩ := t <;> obtain ⟨_, _⟩ := u <;> omega

private theorem not_median_of_alternating {a b c d : Point}
    (hab : Comparable₂ a b) (hbc : Comparable₂ b c) (hcd : Comparable₂ c d)
    (had : Comparable₂ a d) (hy₁ : y a = y b) (hz : z b = z c) (hy₂ : y c = y d)
    (hx : x a = x d) : ¬ ((x b < x a ∧ x a < x c) ∨ (x c < x a ∧ x a < x b)) := by
  rcases comp_of_ytie hab hy₁ with s | s <;>
    rcases comp_of_ztie hbc hz with t | t <;>
    rcases comp_of_ytie hcd hy₂ with u | u <;>
    rcases comp_of_xtie had hx with v | v <;>
    obtain ⟨_, _⟩ := s <;> obtain ⟨_, _⟩ := t <;>
    obtain ⟨_, _⟩ := u <;> obtain ⟨_, _⟩ := v <;> omega

private def swapYZ (p : Point) : Point := (x p, z p, y p)

private theorem swap_ahead {p q : Point} : Ahead (swapYZ p) (swapYZ q) ↔ Ahead p q := by
  simp only [Ahead, swapYZ, x, y, z]
  tauto

private theorem swap_comp {p q : Point} (h : Comparable₂ p q) :
    Comparable₂ (swapYZ p) (swapYZ q) := by
  simpa only [Comparable₂, swap_ahead] using h

private theorem rev_comp {p q : Point} (h : Comparable₂ p q) : Comparable₂ q p := by
  exact h.symm

private theorem asymm_ahead {p q : Point} (h : Ahead p q) : ¬ Ahead q p := by
  unfold Ahead at *
  omega

private theorem no_alt_path {a b c d e : Point} {A C E : ℕ}
    (hx_a : x a ∈ Set.Icc 1 3) (hx_b : x b ∈ Set.Icc 1 3) (hx_c : x c ∈ Set.Icc 1 3)
    (hx_d : x d ∈ Set.Icc 1 3) (hx_e : x e ∈ Set.Icc 1 3)
    (hab : Comparable₂ a b) (hbc : Comparable₂ b c) (hcd : Comparable₂ c d)
    (hde : Comparable₂ d e) (hac : Comparable₂ a c) (hbd : Comparable₂ b d)
    (hce : Comparable₂ c e) (had : Comparable₂ a d) (hbe : Comparable₂ b e)
    (hAC : Ahead a c → A < C) (hCA : Ahead c a → C < A)
    (hCE : Ahead c e → C < E) (hEC : Ahead e c → E < C)
    (hEA : Ahead e a → E < A) (hAE : Ahead a e → A < E)
    (hy₁ : y a = y b) (hz₁ : z b = z c) (hy₂ : y c = y d) (hz₂ : z d = z e) : False := by
  have order_ab := comp_of_ytie hab hy₁
  have order_bc := comp_of_ztie hbc hz₁
  have order_cd := comp_of_ytie hcd hy₂
  have order_de := comp_of_ztie hde hz₂
  have hx_ab : x a ≠ x b := by omega
  have hx_bc : x b ≠ x c := by omega
  have hx_cd : x c ≠ x d := by omega
  have hx_de : x d ≠ x e := by omega
  have hx_ac := distinct_x_of_alternating hab hbc hac hy₁ hz₁
  have hx_bd := distinct_x_of_alternating (rev_comp hcd) (rev_comp hbc) (rev_comp hbd) hy₂.symm hz₁.symm
  have hx_ce := distinct_x_of_alternating hcd hde hce hy₂ hz₂
  simp only [Set.mem_Icc] at hx_a hx_b hx_c hx_d hx_e
  have hx_ad : x a = x d := by omega
  have hx_be : x b = x e := by omega
  have hmed_a := not_median_of_alternating hab hbc hcd had hy₁ hz₁ hy₂ hx_ad
  have hmed_b : ¬ ((x c < x b ∧ x b < x d) ∨ (x d < x b ∧ x b < x c)) :=
    not_median_of_alternating (a := swapYZ b) (b := swapYZ c) (c := swapYZ d) (d := swapYZ e)
      (swap_comp hbc) (swap_comp hcd) (swap_comp hde)
      (swap_comp hbe) hz₁ hy₂ hz₂ hx_be
  have order_ad := comp_of_xtie had hx_ad
  have order_be := comp_of_xtie hbe hx_be
  rcases lt_or_gt_of_ne hx_ab with h | h
  · have hx_ac' : x a < x c := by omega
    have hx_cb' : x c < x b := by omega
    have h₁ := hAC (Or.inr (Or.inl ⟨hx_ac', by omega⟩))
    have h₂ := hCE (Or.inl ⟨by omega, by omega⟩)
    have h₃ := hEA (Or.inr (Or.inr ⟨by omega, by omega⟩))
    omega
  · have hx_ca' : x c < x a := by omega
    have hx_bc' : x b < x c := by omega
    have h₁ := hCA (Or.inr (Or.inl ⟨hx_ca', by omega⟩))
    have h₂ := hEC (Or.inl ⟨by omega, by omega⟩)
    have h₃ := hAE (Or.inr (Or.inr ⟨by omega, by omega⟩))
    omega

private def point (a : Fin 3 → ℕ) : Point := (a 0, a 1, a 2)

private theorem vec_point (a : Fin 3 → ℕ) : vec (point a) = a := by
  funext i
  fin_cases i <;> rfl

/-- In width three, five distinct sequence positions cannot form a path of four alternating
    equalities of the second and third coordinates. The positions may appear in any time order. -/
theorem no_alternating_five (s : List (Fin 3 → ℕ)) (hs : IsIncreasing₂ s)
    (i : Fin 5 → Fin s.length) (hi : Function.Injective i)
    (hx : ∀ j, (s.get (i j)) 0 ∈ Set.Icc 1 3)
    (hy₁ : s.get (i 0) 1 = s.get (i 1) 1)
    (hz₁ : s.get (i 1) 2 = s.get (i 2) 2)
    (hy₂ : s.get (i 2) 1 = s.get (i 3) 1)
    (hz₂ : s.get (i 3) 2 = s.get (i 4) 2) : False := by
  let p (j : Fin 5) := point (s.get (i j))
  have direction (j k : Fin 5) (h : i j < i k) : Ahead (p j) (p k) := by
    rw [ahead_vec]
    change lt₂ (vec (point (s.get (i j)))) (vec (point (s.get (i k))))
    rw [vec_point, vec_point]
    exact List.pairwise_iff_get.1 hs (i j) (i k) h
  have comp (j k : Fin 5) (h : j ≠ k) : Comparable₂ (p j) (p k) := by
    rcases lt_or_gt_of_ne (hi.ne h) with h' | h'
    · exact Or.inl (direction j k h')
    · exact Or.inr (direction k j h')
  have chronology (j k : Fin 5) (h : Ahead (p j) (p k)) : (i j).val < (i k).val := by
    rcases lt_trichotomy (i j) (i k) with hl | he | hg
    · exact hl
    · have h' := hi he
      subst k
      exact (asymm_ahead h h).elim
    · exact (asymm_ahead h (direction k j hg)).elim
  exact no_alt_path (a := p 0) (b := p 1) (c := p 2) (d := p 3) (e := p 4)
    (hx 0) (hx 1) (hx 2) (hx 3) (hx 4)
    (comp 0 1 (by decide)) (comp 1 2 (by decide)) (comp 2 3 (by decide)) (comp 3 4 (by decide))
    (comp 0 2 (by decide)) (comp 1 3 (by decide)) (comp 2 4 (by decide)) (comp 0 3 (by decide))
    (comp 1 4 (by decide)) (chronology 0 2) (chronology 2 0) (chronology 2 4)
    (chronology 4 2) (chronology 4 0) (chronology 0 4) hy₁ hz₁ hy₂ hz₂

#print axioms no_alternating_five

/-- The lists bounded on each coordinate by the corresponding side of a rectangular box. -/
def InRectangle (a b c : ℕ) (s : List (Fin 3 → ℕ)) : Prop :=
  ∀ v ∈ s, v 0 ∈ Set.Icc 1 a ∧ v 1 ∈ Set.Icc 1 b ∧ v 2 ∈ Set.Icc 1 c

/-- Rectangular analogue of `Arxiv.«1609.08688».maximalLength`. -/
noncomputable def rectangularMaximalLength (a b c : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : InRectangle a b c s) (_ : IsIncreasing₂ s) }

private theorem bdd_of_rectangle (a b c : ℕ) :
    BddAbove { List.length s | (s) (_ : InRectangle a b c s) (_ : IsIncreasing₂ s) } := by
  let n := max 2 (max a (max b c))
  have hn : 2 ≤ n := le_max_left _ _
  have ha : a ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hb : b ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc : c ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨n^2, ?_⟩
  rintro _ ⟨s, hr, hs, rfl⟩
  have hr' : ∀ v ∈ s, Set.range v ⊆ Set.Icc 1 n := by
    intro v hv _ h
    obtain ⟨j, rfl⟩ := h
    obtain ⟨h₀, h₁, h₂⟩ := hr v hv
    fin_cases j
    · exact ⟨h₀.1, h₀.2.trans ha⟩
    · exact ⟨h₁.1, h₁.2.trans hb⟩
    · exact ⟨h₂.1, h₂.2.trans hc⟩
  by_contra! h
  obtain ⟨i, j, hij, h₀, h₁⟩ := exists_pair_of_mem_Icc hn hr' h
  rcases lt_or_gt_of_ne hij with h | h
  · exact not_lt₂_of_exists 0 1 zero_ne_one h₀.ge h₁.ge (List.pairwise_iff_get.1 hs i j h)
  · exact not_lt₂_of_exists 0 1 zero_ne_one h₀.le h₁.le (List.pairwise_iff_get.1 hs j i h)

/-- The rectangular definition specializes exactly to the upstream cubical definition. -/
theorem rectangular_eq_cube (n : ℕ) : rectangularMaximalLength n n n = maximalLength n := by
  have h (s : List (Fin 3 → ℕ)) : InRectangle n n n s ↔ ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n := by
    constructor
    · intro hs a ha _ h
      obtain ⟨j, rfl⟩ := h
      obtain ⟨h₀, h₁, h₂⟩ := hs a ha
      fin_cases j <;> assumption
    · intro hs a ha
      exact ⟨hs a ha ⟨0, rfl⟩, hs a ha ⟨1, rfl⟩, hs a ha ⟨2, rfl⟩⟩
  simp only [rectangularMaximalLength, maximalLength, h]

/-- The lower bound attained by the explicit width-three construction. -/
theorem widthThree_lower (n : ℕ) : 8*n/5 ≤ rectangularMaximalLength 3 n n := by
  obtain ⟨s, hlen, hs, hr⟩ := widthThree_witness n
  exact le_csSup (bdd_of_rectangle 3 n n) ⟨s, hr, hs, hlen⟩

#print axioms rectangular_eq_cube
#print axioms widthThree_lower
end GowersLongWidthThree
