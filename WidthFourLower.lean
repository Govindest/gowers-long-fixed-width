module

public import GowersLongDefinitions

@[expose] public section

/-! Exact-length lower witnesses for equal last-coordinate capacities and first width four. -/

namespace GowersLongWidthFour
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
  (1 ≤ x p ∧ x p ≤ 4) ∧ (1 ≤ y p ∧ y p ≤ n) ∧ (1 ≤ z p ∧ z p ≤ n)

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

private def block : List Point :=
  [(1,1,1),(2,1,2),(3,2,1),(4,2,2)]

private def tail : ℕ → List Point
  | 0 => []
  | _ => [(1,1,1)]

private theorem block_correct : block.Pairwise Ahead ∧ ∀ p ∈ block, InBox 2 p := by
  decide

private theorem tail_correct (r : ℕ) (hr : r < 2) :
    (tail r).length = r ∧ (tail r).Pairwise Ahead ∧ ∀ p ∈ tail r, InBox r p := by
  interval_cases r <;> decide

private def pack (r : ℕ) : ℕ → List Point
  | 0 => tail r
  | q+1 => block ++ (pack r q).map (shift 2)

private theorem pack_correct {r : ℕ} (hr : r < 2) (q : ℕ) :
    (pack r q).length = 4 * q + r ∧ (pack r q).Pairwise Ahead ∧
      ∀ p ∈ pack r q, InBox (2 * q + r) p := by
  induction q with
  | zero => simpa [pack] using tail_correct r hr
  | succ q ih =>
    obtain ⟨hlen, hp, hb⟩ := ih
    rw [pack]
    refine ⟨by simp [block, hlen]; omega, ?_, ?_⟩
    · rw [List.pairwise_append, List.pairwise_map]
      refine ⟨block_correct.1, hp.imp ?_, ?_⟩
      · intro a b hab
        exact (shift_ahead 2 a b).2 hab
      · intro a ha b h_b
        obtain ⟨b', h_b', rfl⟩ := List.mem_map.1 h_b
        exact separated 2 (2*q+r) (block_correct.2 a ha) (hb b' h_b')
    · intro p h
      have hn : 2 + (2 * q + r) = 2 * (q + 1) + r := by omega
      rw [← hn]
      rcases List.mem_append.1 h with h | h
      · obtain ⟨hx, ⟨hy₁, hy₂⟩, hz₁, hz₂⟩ := block_correct.2 p h
        exact ⟨hx, ⟨hy₁, by omega⟩, hz₁, by omega⟩
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 h
        exact shift_box 2 (hb p' hp')

/-- A `2`-increasing list of optimal candidate length, in the original `lt₂` order,
    in `[4] × [n] × [n]` for every natural `n`. -/
theorem widthFour_witness (n : ℕ) :
    ∃ s : List (Fin 3 → ℕ), s.length = 2*n-n%2 ∧ IsIncreasing₂ s ∧
      ∀ a ∈ s, (a 0 ∈ Set.Icc 1 4) ∧ (a 1 ∈ Set.Icc 1 n) ∧ (a 2 ∈ Set.Icc 1 n) := by
  obtain ⟨hlen, hp, hb⟩ := pack_correct (Nat.mod_lt n (by decide : 0 < 2)) (n/2)
  refine ⟨(pack (n%2) (n/2)).map vec, ?_, ?_, ?_⟩
  · rw [List.length_map, hlen]
    omega
  · unfold IsIncreasing₂
    rw [List.pairwise_map]
    exact hp.imp (fun {p q} h => (ahead_vec p q).1 h)
  · intro a ha
    obtain ⟨p, h_p, rfl⟩ := List.mem_map.1 ha
    have hn : 2*(n/2)+n%2 = n := by omega
    simpa [vec, InBox, hn] using hb p h_p

#print axioms widthFour_witness

end GowersLongWidthFour
