import WidthThree

/-! Counting coordinate supports directly through the degrees of their fibers. -/

namespace GowersLongWidthThree
open Arxiv.«1609.08688» Finset

section Counting

variable {ι : Type*} [Fintype ι]

/-- The number of positions having the same coordinate value as `i`. -/
def fiberDegree (f : ι → ℕ) (i : ι) : ℕ := ((univ : Finset ι).filter (fun j => f j = f i)).card

lemma fiberDegree_pos (f : ι → ℕ) (i : ι) : 0 < fiberDegree f i := by
  apply card_pos.2
  exact ⟨i, by simp⟩

lemma fiberDegree_eq_of_eq (f : ι → ℕ) {i j : ι} (h : f i = f j) :
    fiberDegree f i = fiberDegree f j := by simp [fiberDegree, h]

/-- Each fiber of degree at most three contributes exactly six units to the total. -/
lemma sum_fiberDegree_weight (f : ι → ℕ) (hf : ∀ i, fiberDegree f i ≤ 3) :
    (∑ i, 6 / fiberDegree f i) = 6 * ((univ : Finset ι).image f).card := by
  let ran := (univ : Finset ι).image f
  have hmaps : ∀ i ∈ (univ : Finset ι), f i ∈ ran := fun i hi => mem_image_of_mem f hi
  rw [← sum_fiberwise_of_maps_to hmaps]
  change (∑ v ∈ ran, ∑ i ∈ univ.filter (fun j => f j = v), 6 / fiberDegree f i) = 6 * ran.card
  have hfiber (v : ℕ) (hv : v ∈ ran) :
      (∑ i ∈ univ.filter (fun j => f j = v), 6 / fiberDegree f i) = 6 := by
    obtain ⟨j, -, hj⟩ := mem_image.1 hv
    subst v
    have hg : ∀ i ∈ univ.filter (fun i => f i = f j), 6 / fiberDegree f i = 6 / fiberDegree f j := by
      intro i hi
      rw [fiberDegree_eq_of_eq f (mem_filter.1 hi).2]
    rw [sum_congr rfl hg, sum_const, nsmul_eq_mul]
    change fiberDegree f j * (6 / fiberDegree f j) = 6
    have hpos := fiberDegree_pos f j
    have hle := hf j
    interval_cases fiberDegree f j <;> decide
  rw [sum_congr rfl hfiber, sum_const, nsmul_eq_mul, mul_comm]
  rfl

def Interior (f g : ι → ℕ) (i : ι) : Prop := fiberDegree f i = 2 ∧ fiberDegree g i = 2
def Endpoint (f g : ι → ℕ) (i : ι) : Prop :=
  (fiberDegree f i = 2 ∧ fiberDegree g i = 1) ∨ (fiberDegree f i = 1 ∧ fiberDegree g i = 2)

/-- The width-three incidence count from local degree and endpoint conditions. -/
theorem four_support_ge_five_points (f g : ι → ℕ)
    (hdegree : ∀ i, fiberDegree f i + fiberDegree g i ≤ 4)
    (endpoints : ∃ e : ι → ι, (∀ i, Interior f g i → Endpoint f g (e i)) ∧
      Set.InjOn e {i | Interior f g i}) :
    5 * Fintype.card ι ≤ 4 * (((univ : Finset ι).image f).card + ((univ : Finset ι).image g).card) := by
  classical
  let ins := (univ : Finset ι).filter (Interior f g)
  let ends := (univ : Finset ι).filter (Endpoint f g)
  obtain ⟨e, hmaps, hinj⟩ := endpoints
  have hcard : ins.card ≤ ends.card := by
    apply card_le_card_of_injOn e
    · intro i hi
      exact mem_filter.2 ⟨mem_univ _, hmaps i (mem_filter.1 hi).2⟩
    · intro i hi j hj he
      exact hinj (mem_filter.1 hi).2 (mem_filter.1 hj).2 he
  have hle (i : ι) :
      15 + (if Endpoint f g i then 3 else 0) ≤
        2 * (6 / fiberDegree f i + 6 / fiberDegree g i) + (if Interior f g i then 3 else 0) := by
    have hf := fiberDegree_pos f i
    have hg := fiberDegree_pos g i
    have ht := hdegree i
    have hf' : fiberDegree f i ≤ 3 := by omega
    have hg' : fiberDegree g i ≤ 3 := by omega
    unfold Endpoint Interior
    interval_cases fiberDegree f i <;> interval_cases fiberDegree g i <;> norm_num at *
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hle i)
  simp only [sum_add_distrib, sum_const, sum_ite, nsmul_eq_mul,
    card_univ, ← mul_sum] at hs
  change Fintype.card ι * 15 + ends.card * 3 ≤
    2 * ((∑ i, 6 / fiberDegree f i) + ∑ i, 6 / fiberDegree g i) + ins.card * 3 at hs
  rw [sum_fiberDegree_weight f (fun i => by have := fiberDegree_pos g i; have := hdegree i; omega),
      sum_fiberDegree_weight g (fun i => by have := fiberDegree_pos f i; have := hdegree i; omega)] at hs
  omega

#print axioms four_support_ge_five_points
end Counting

section Sequence

variable {s : List (Fin 3 → ℕ)}

private abbrev Coord (s : List (Fin 3 → ℕ)) (k : Fin 3) (i : Fin s.length) := s.get i k
local notation "X" => Coord s 0
local notation "Y" => Coord s 1
local notation "Z" => Coord s 2

private theorem tied_lt (a b : Fin 3 → ℕ) (h : lt₂ a b) {i j : Fin 3}
    (hij : i ≠ j) (heq : a i = b i) : a j < b j :=
  lt_of_not_ge (fun hle => not_lt₂_of_exists i j hij heq.ge hle h)

private theorem distinct_of_tied (hs : IsIncreasing₂ s) {a b : Fin s.length}
    (hab : a ≠ b) {i j : Fin 3} (hij : i ≠ j) (h : Coord s i a = Coord s i b) :
    Coord s j a ≠ Coord s j b := by
  rcases lt_or_gt_of_ne hab with ht | ht
  · exact (tied_lt _ _ (List.pairwise_iff_get.1 hs a b ht) hij h).ne
  · exact (tied_lt _ _ (List.pairwise_iff_get.1 hs b a ht) hij h.symm).ne'

private theorem orders_of_tied (hs : IsIncreasing₂ s) {a b : Fin s.length}
    (hab : a ≠ b) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (h : Coord s i a = Coord s i b) :
    (Coord s j a < Coord s j b ∧ Coord s k a < Coord s k b) ∨
      (Coord s j b < Coord s j a ∧ Coord s k b < Coord s k a) := by
  rcases lt_or_gt_of_ne hab with ht | ht
  · have h₀ := List.pairwise_iff_get.1 hs a b ht
    exact Or.inl ⟨tied_lt _ _ h₀ hij h, tied_lt _ _ h₀ hik h⟩
  · have h₀ := List.pairwise_iff_get.1 hs b a ht
    exact Or.inr ⟨tied_lt _ _ h₀ hij h.symm, tied_lt _ _ h₀ hik h.symm⟩

private theorem different_slices_of_two_ties (hs : IsIncreasing₂ s) {a b c : Fin s.length}
    (hab : a ≠ b) (hbc : b ≠ c) (hy : Y a = Y b) (hz : Z b = Z c) : X a ≠ X c := by
  intro hx
  by_cases h : a = c
  · subst c
    exact distinct_of_tied hs hab (i := 1) (j := 2) (by decide) hy hz.symm
  · have h₁ := orders_of_tied hs hab (i := 1) (j := 0) (k := 2) (by decide) (by decide) hy
    have h₂ := orders_of_tied hs hbc (i := 2) (j := 0) (k := 1) (by decide) (by decide) hz
    have h₃ := orders_of_tied hs h (i := 0) (j := 1) (k := 2) (by decide) (by decide) hx
    omega

private def neighbors {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (i : ι) : Finset ι :=
  (univ.filter (fun j => f j = f i)).erase i

private theorem mem_neighbors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) (i j : ι) : j ∈ neighbors f i ↔ j ≠ i ∧ f j = f i := by
  simp [neighbors]

private theorem card_neighbors {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (i : ι) :
    (neighbors f i).card + 1 = fiberDegree f i := by
  unfold neighbors
  rw [card_erase_of_mem (by simp)]
  have hp := fiberDegree_pos f i
  change fiberDegree f i - 1 + 1 = fiberDegree f i
  omega

private theorem union_neighbors_disjoint (hs : IsIncreasing₂ s) (i : Fin s.length) :
    Disjoint (neighbors Y i) (neighbors Z i) := by
  refine disjoint_left.2 ?_
  intro j hjy hjz
  obtain ⟨hji, hy⟩ := (mem_neighbors Y i j).1 hjy
  have hz := ((mem_neighbors Z i j).1 hjz).2
  exact distinct_of_tied hs hji (i := 1) (j := 2) (by decide) hy hz

private theorem degree_sum_le_four (hs : IsIncreasing₂ s) (hx : ∀ i, X i ∈ Set.Icc 1 3)
    (i : Fin s.length) : fiberDegree Y i + fiberDegree Z i ≤ 4 := by
  let S := neighbors Y i ∪ neighbors Z i
  let slots := (Finset.Icc 1 (3 : ℕ)).erase (X i)
  have hslots : slots.card = 2 := by
    unfold slots
    rw [card_erase_of_mem (Finset.mem_Icc.2 (hx i))]
    decide
  have hinj : S.card ≤ slots.card := by
    apply card_le_card_of_injOn X
    · intro j hj
      have hne : X j ≠ X i := by
        rcases mem_union.1 hj with hj | hj
        · obtain ⟨hji, ht⟩ := (mem_neighbors Y i j).1 hj
          exact distinct_of_tied hs hji (i := 1) (j := 0) (by decide) ht
        · obtain ⟨hji, ht⟩ := (mem_neighbors Z i j).1 hj
          exact distinct_of_tied hs hji (i := 2) (j := 0) (by decide) ht
      exact mem_erase.2 ⟨hne, Finset.mem_Icc.2 (hx j)⟩
    · intro p hp q hq heq
      by_contra hpq
      rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
      · have h₁ := ((mem_neighbors Y i p).1 hp).2
        have h₂ := ((mem_neighbors Y i q).1 hq).2
        exact distinct_of_tied hs hpq (i := 1) (j := 0) (by decide) (h₁.trans h₂.symm) heq
      · obtain ⟨hne₁, ht₁⟩ := (mem_neighbors Y i p).1 hp
        obtain ⟨hne₂, ht₂⟩ := (mem_neighbors Z i q).1 hq
        exact different_slices_of_two_ties hs hne₁ hne₂.symm ht₁ ht₂.symm heq
      · obtain ⟨hne₁, ht₁⟩ := (mem_neighbors Z i p).1 hp
        obtain ⟨hne₂, ht₂⟩ := (mem_neighbors Y i q).1 hq
        exact different_slices_of_two_ties hs hne₂ hne₁.symm ht₂ ht₁.symm heq.symm
      · have h₁ := ((mem_neighbors Z i p).1 hp).2
        have h₂ := ((mem_neighbors Z i q).1 hq).2
        exact distinct_of_tied hs hpq (i := 2) (j := 0) (by decide) (h₁.trans h₂.symm) heq
  rw [hslots] at hinj
  have hunion : S.card = (neighbors Y i).card + (neighbors Z i).card :=
    card_union_of_disjoint (union_neighbors_disjoint hs i)
  have hy := card_neighbors Y i
  have hz := card_neighbors Z i
  omega

private theorem mem_neighbors_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) {i j : ι} (h : j ∈ neighbors f i) : i ∈ neighbors f j := by
  obtain ⟨hne, he⟩ := (mem_neighbors f i j).1 h
  exact (mem_neighbors f j i).2 ⟨hne.symm, he.symm⟩

private theorem neighbor_of_degree_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) {i : ι} (h : fiberDegree f i = 2) : ∃ j, j ∈ neighbors f i := by
  apply card_pos.1
  have hc := card_neighbors f i
  omega

set_option maxHeartbeats 1000000 in
private theorem endpoint_neighbor (hs : IsIncreasing₂ s) (hx : ∀ i, X i ∈ Set.Icc 1 3)
    {i : Fin s.length} (hi : Interior Y Z i) :
    ∃ j, Endpoint Y Z j ∧ i ∈ neighbors Y j ∪ neighbors Z j := by
  obtain ⟨b, hb⟩ := neighbor_of_degree_two Y hi.1
  obtain ⟨c, hc⟩ := neighbor_of_degree_two Z hi.2
  by_cases hbe : Endpoint Y Z b
  · exact ⟨b, hbe, mem_union_left _ (mem_neighbors_symm Y hb)⟩
  by_cases hce : Endpoint Y Z c
  · exact ⟨c, hce, mem_union_right _ (mem_neighbors_symm Z hc)⟩
  exfalso
  obtain ⟨hbi, hby⟩ := (mem_neighbors Y i b).1 hb
  obtain ⟨hci, hcz⟩ := (mem_neighbors Z i c).1 hc
  have h_bx : X b ≠ X i := distinct_of_tied hs hbi (i := 1) (j := 0) (by decide) hby
  have h_cx : X c ≠ X i := distinct_of_tied hs hci (i := 2) (j := 0) (by decide) hcz
  have h_bcx := different_slices_of_two_ties hs hbi hci.symm hby hcz.symm
  have hbc : b ≠ c := fun h => h_bcx (congrArg X h)
  have dy_b : fiberDegree Y b = 2 := (fiberDegree_eq_of_eq Y hby).trans hi.1
  have dz_c : fiberDegree Z c = 2 := (fiberDegree_eq_of_eq Z hcz).trans hi.2
  have dz_b : fiberDegree Z b = 2 := by
    have hf := fiberDegree_pos Z b
    have ht := degree_sum_le_four hs hx b
    unfold Endpoint at hbe
    omega
  have dy_c : fiberDegree Y c = 2 := by
    have hf := fiberDegree_pos Y c
    have ht := degree_sum_le_four hs hx c
    unfold Endpoint at hce
    omega
  obtain ⟨a, ha⟩ := neighbor_of_degree_two Z dz_b
  obtain ⟨d, hd⟩ := neighbor_of_degree_two Y dy_c
  obtain ⟨hab, haz⟩ := (mem_neighbors Z b a).1 ha
  obtain ⟨hdc, hdy⟩ := (mem_neighbors Y c d).1 hd
  have hbz : Z b ≠ Z i := distinct_of_tied hs hbi (i := 1) (j := 2) (by decide) hby
  have hcy : Y c ≠ Y i := distinct_of_tied hs hci (i := 2) (j := 1) (by decide) hcz
  have hai : a ≠ i := by
    intro h
    subst a
    exact hbz haz.symm
  have hac : a ≠ c := by
    intro h
    subst a
    exact hbz (haz.symm.trans hcz)
  have hdi : d ≠ i := by
    intro h
    subst d
    exact hcy hdy.symm
  have hdb : d ≠ b := by
    intro h
    subst d
    exact hcy (hdy.symm.trans hby)
  have had : a ≠ d := by
    have h_xab := distinct_of_tied hs hab (i := 2) (j := 0) (by decide) haz
    have h_xai := (different_slices_of_two_ties hs hbi.symm hab.symm hby.symm haz.symm).symm
    have h_a := hx a
    have h_b := hx b
    have h_c := hx c
    have h_i := hx i
    simp only [Set.mem_Icc] at h_a h_b h_c h_i
    have h_ac : X a = X c := by omega
    intro h
    subst d
    exact distinct_of_tied hs hdc (i := 1) (j := 0) (by decide) hdy h_ac
  let p : Fin 5 → Fin s.length := ![d,c,i,b,a]
  have hp : Function.Injective p := by
    intro j k h
    fin_cases j <;> fin_cases k <;>
      first
      | rfl
      | exact (hdc h).elim | exact (hdc h.symm).elim
      | exact (hdi h).elim | exact (hdi h.symm).elim
      | exact (hdb h).elim | exact (hdb h.symm).elim
      | exact (had h).elim | exact (had h.symm).elim
      | exact (hci h).elim | exact (hci h.symm).elim
      | exact (hbc h).elim | exact (hbc h.symm).elim
      | exact (hac h).elim | exact (hac h.symm).elim
      | exact (hbi h).elim | exact (hbi h.symm).elim
      | exact (hai h).elim | exact (hai h.symm).elim
      | exact (hab h).elim | exact (hab h.symm).elim
  exact no_alternating_five s hs p hp (fun j => hx (p j)) hdy hcz hby.symm haz.symm

private theorem choose_endpoints (hs : IsIncreasing₂ s) (hx : ∀ i, X i ∈ Set.Icc 1 3) :
    ∃ e : Fin s.length → Fin s.length, (∀ i, Interior Y Z i → Endpoint Y Z (e i)) ∧
      Set.InjOn e {i | Interior Y Z i} := by
  classical
  have he (i : Fin s.length) : ∃ j, ¬ Interior Y Z i ∨
      (Endpoint Y Z j ∧ i ∈ neighbors Y j ∪ neighbors Z j) := by
    by_cases hi : Interior Y Z i
    · obtain ⟨j, hj⟩ := endpoint_neighbor hs hx hi
      exact ⟨j, Or.inr hj⟩
    · exact ⟨i, Or.inl hi⟩
  choose e he using he
  have hits (i : Fin s.length) (hi : Interior Y Z i) :=
    (he i).resolve_left (fun h => h hi)
  refine ⟨e, fun i hi => (hits i hi).1, ?_⟩
  intro i hi j hj hie
  have hi' := hits i hi
  have hj' := hits j hj
  rw [← hie] at hj'
  apply card_le_one.1 _ i hi'.2 j hj'.2
  rw [card_union_of_disjoint (union_neighbors_disjoint hs (e i))]
  have hy := card_neighbors Y (e i)
  have hz := card_neighbors Z (e i)
  have h := hi'.1
  unfold Endpoint at h
  omega

/-- A width-three list has at most four points per five units of the two other capacities. -/
theorem widthThree_upper_list (hs : IsIncreasing₂ s) {b c : ℕ} (hr : InRectangle 3 b c s) :
    5*s.length ≤ 4*(b+c) := by
  have get_mem (i : Fin s.length) : s.get i ∈ s := List.get_mem s i
  have hx (i : Fin s.length) : X i ∈ Set.Icc 1 3 := (hr _ (get_mem i)).1
  have hy : ((univ : Finset (Fin s.length)).image Y).card ≤ b := by
    calc
      _ ≤ (Finset.Icc 1 b).card := by
        apply card_le_card
        intro x hx
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        exact Finset.mem_Icc.2 (hr _ (get_mem i)).2.1
      _ = b := by simp [Nat.card_Icc]
  have hz : ((univ : Finset (Fin s.length)).image Z).card ≤ c := by
    calc
      _ ≤ (Finset.Icc 1 c).card := by
        apply card_le_card
        intro x hx
        obtain ⟨i, -, rfl⟩ := mem_image.1 hx
        exact Finset.mem_Icc.2 (hr _ (get_mem i)).2.2
      _ = c := by simp [Nat.card_Icc]
  have h := four_support_ge_five_points Y Z (degree_sum_le_four hs hx) (choose_endpoints hs hx)
  simp only [Fintype.card_fin] at h
  omega

/-- The exact diagonal value of the width-three rectangular extremum. -/
theorem widthThree_exact (n : ℕ) : rectangularMaximalLength 3 n n = 8*n/5 := by
  refine le_antisymm ?_ (widthThree_lower n)
  unfold rectangularMaximalLength
  apply csSup_le
  · exact ⟨0, [], by simp [InRectangle], isIncreasing₂_nil, rfl⟩
  · rintro _ ⟨s, hr, hs, rfl⟩
    have h := widthThree_upper_list hs hr
    omega

#print axioms widthThree_upper_list
#print axioms widthThree_exact
end Sequence
end GowersLongWidthThree
