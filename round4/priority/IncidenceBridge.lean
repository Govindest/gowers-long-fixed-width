import WidthFourUpper
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
The graph of the two projected ranks and the isolation of its cycles.
The vertex type includes unused ranks, so restrictions can be expressed without casts.
-/

namespace GowersLongWidthFour

open Finset SimpleGraph
open Arxiv.«1609.08688» GowersLongWidthThree

abbrev RankVertex := ℕ ⊕ ℕ

section Graph

variable {ι : Type*}

/-- Join a row to a column exactly when some active triple occupies their cell. -/
def incidenceGraph (a : Finset ι) (y z : ι → ℕ) : SimpleGraph RankVertex where
  Adj
  | Sum.inl r, Sum.inr c => ∃ i ∈ a, y i = r ∧ z i = c
  | Sum.inr c, Sum.inl r => ∃ i ∈ a, y i = r ∧ z i = c
  | _, _ => False
  symm := ⟨fun {v w} => by cases v <;> cases w <;> exact id⟩
  loopless := ⟨fun v => by cases v <;> exact id⟩

variable {a : Finset ι} {x y z : ι → ℕ}

@[simp] theorem incidence_adj_left_right {r c : ℕ} :
    (incidenceGraph a y z).Adj (Sum.inl r) (Sum.inr c) ↔
      ∃ i ∈ a, y i = r ∧ z i = c := Iff.rfl

@[simp] theorem incidence_adj_right_left {r c : ℕ} :
    (incidenceGraph a y z).Adj (Sum.inr c) (Sum.inl r) ↔
      ∃ i ∈ a, y i = r ∧ z i = c := Iff.rfl

@[simp] theorem incidence_adj_left_left {r s : ℕ} :
    ¬ (incidenceGraph a y z).Adj (Sum.inl r) (Sum.inl s) := id

@[simp] theorem incidence_adj_right_right {c d : ℕ} :
    ¬ (incidenceGraph a y z).Adj (Sum.inr c) (Sum.inr d) := id

theorem incidence_adj_at_index {i : ι} (hi : i ∈ a) :
    (incidenceGraph a y z).Adj (Sum.inl (y i)) (Sum.inr (z i)) := ⟨i, hi, rfl, rfl⟩

theorem index_eq_of_same_cell (h : Conditions a x y z)
    {i j : ι} (hi : i ∈ a) (hj : j ∈ a) (hy : y i = y j) (hz : z i = z j) : i = j := by
  by_contra hne
  have hc := h.yTie i hi j hj hne hy
  unfold Align at hc
  omega

/-- The active indices whose cells occur as edges of the subgraph. -/
noncomputable def subgraphIndices (a : Finset ι) (y z : ι → ℕ)
    (H : (incidenceGraph a y z).Subgraph) : Finset ι := by
  classical
  exact a.filter fun i => H.Adj (Sum.inl (y i)) (Sum.inr (z i))

@[simp] theorem mem_subgraphIndices {H : (incidenceGraph a y z).Subgraph} {i : ι} :
    i ∈ subgraphIndices a y z H ↔ i ∈ a ∧ H.Adj (Sum.inl (y i)) (Sum.inr (z i)) := by
  classical
  simp [subgraphIndices]

theorem subgraphIndices_subset (H : (incidenceGraph a y z).Subgraph) :
    subgraphIndices a y z H ⊆ a := fun _ hi => (mem_subgraphIndices.mp hi).1

theorem incidence_subgraphIndices (H : (incidenceGraph a y z).Subgraph) :
    incidenceGraph (subgraphIndices a y z H) y z = H.spanningCoe := by
  ext v w
  cases v with
  | inl r =>
    cases w with
    | inl r' =>
      change False ↔ H.Adj (Sum.inl r) (Sum.inl r')
      exact ⟨False.elim, fun h => h.adj_sub⟩
    | inr c =>
      change (∃ i ∈ subgraphIndices a y z H, y i = r ∧ z i = c) ↔ H.Adj (Sum.inl r) (Sum.inr c)
      constructor
      · rintro ⟨i, hi, rfl, rfl⟩
        exact (mem_subgraphIndices.mp hi).2
      · intro h
        obtain ⟨i,hi,hy,hz⟩ := h.adj_sub
        exact ⟨i, mem_subgraphIndices.mpr ⟨hi, by simpa [hy,hz] using h⟩, hy,hz⟩
  | inr c =>
    cases w with
    | inl r =>
      change (∃ i ∈ subgraphIndices a y z H, y i = r ∧ z i = c) ↔ H.Adj (Sum.inr c) (Sum.inl r)
      constructor
      · rintro ⟨i, hi, rfl, rfl⟩
        exact (mem_subgraphIndices.mp hi).2.symm
      · intro h
        obtain ⟨i,hi,hy,hz⟩ := h.symm.adj_sub
        exact ⟨i, mem_subgraphIndices.mpr ⟨hi, by simpa [hy,hz] using h.symm⟩, hy,hz⟩
    | inr c' =>
      change False ↔ H.Adj (Sum.inr c) (Sum.inr c')
      exact ⟨False.elim, fun h => h.adj_sub⟩

theorem neighborSet_incidence_row (a : Finset ι) (y z : ι → ℕ) (r : ℕ) :
    (incidenceGraph a y z).neighborSet (Sum.inl r) =
      (((a.filter fun i => y i = r).image fun i => (Sum.inr (z i) : RankVertex)) : Set RankVertex) := by
  ext v
  cases v with
  | inl u => simp [SimpleGraph.mem_neighborSet]
  | inr c => simp [SimpleGraph.mem_neighborSet, and_assoc]

theorem neighborSet_incidence_col (a : Finset ι) (y z : ι → ℕ) (c : ℕ) :
    (incidenceGraph a y z).neighborSet (Sum.inr c) =
      (((a.filter fun i => z i = c).image fun i => (Sum.inl (y i) : RankVertex)) : Set RankVertex) := by
  ext v
  cases v with
  | inl r => simp [SimpleGraph.mem_neighborSet, and_assoc, and_comm]
  | inr u => simp [SimpleGraph.mem_neighborSet]

theorem finite_neighborSet_incidence (a : Finset ι) (y z : ι → ℕ) (v : RankVertex) :
    ((incidenceGraph a y z).neighborSet v).Finite := by
  cases v with
  | inl r => rw [neighborSet_incidence_row]; exact Finset.finite_toSet _
  | inr c => rw [neighborSet_incidence_col]; exact Finset.finite_toSet _

theorem ncard_neighborSet_incidence_row (h : Conditions a x y z) (r : ℕ) :
    ((incidenceGraph a y z).neighborSet (Sum.inl r)).ncard =
      (a.filter fun i => y i = r).card := by
  rw [neighborSet_incidence_row, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro i hi j hj hproj
  obtain ⟨hi,hy⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hjY⟩ := Finset.mem_filter.mp hj
  exact index_eq_of_same_cell h hi hj (hy.trans hjY.symm) (Sum.inr.inj hproj)

theorem ncard_neighborSet_incidence_col (h : Conditions a x y z) (c : ℕ) :
    ((incidenceGraph a y z).neighborSet (Sum.inr c)).ncard =
      (a.filter fun i => z i = c).card := by
  rw [neighborSet_incidence_col, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro i hi j hj hproj
  obtain ⟨hi,hz⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hjZ⟩ := Finset.mem_filter.mp hj
  exact index_eq_of_same_cell h hi hj (Sum.inl.inj hproj) (hz.trans hjZ.symm)

variable {u : RankVertex}

/-- The triples belonging to a cycle are two-regular in both rank projections. -/
theorem cycle_indices_twoRegular (h : Conditions a x y z)
    {p : (incidenceGraph a y z).Walk u u} (hp : p.IsCycle) :
    TwoRegular (subgraphIndices a y z p.toSubgraph) y z := by
  let b := subgraphIndices a y z p.toSubgraph
  have hb : Conditions b x y z := h.restrict (subgraphIndices_subset _)
  have heq : incidenceGraph b y z = p.toSubgraph.spanningCoe := incidence_subgraphIndices _
  constructor
  · intro i hi
    change (b.filter fun j => y j = y i).card = 2
    rw [← ncard_neighborSet_incidence_row hb, heq]
    exact hp.ncard_neighborSet_toSubgraph_eq_two
      ((p.mem_verts_toSubgraph).mp ((mem_subgraphIndices.mp hi).2.fst_mem))
  · intro i hi
    change (b.filter fun j => z j = z i).card = 2
    rw [← ncard_neighborSet_incidence_col hb, heq]
    exact hp.ncard_neighborSet_toSubgraph_eq_two
      ((p.mem_verts_toSubgraph).mp ((mem_subgraphIndices.mp hi).2.snd_mem))

end Graph

section Isolation

variable {ι : Type*}
variable {a : Finset ι} {x y z : ι → ℕ} {u v w : RankVertex}

/-- Cycle vertices have no neighbors in the original graph outside the cycle edges. -/
theorem cycle_incidence_adj_closed (h : Conditions a x y z) (hi : CoresIsolated a y z)
    {p : (incidenceGraph a y z).Walk u u} (hp : p.IsCycle)
    (hv : v ∈ p.support) (hadj : (incidenceGraph a y z).Adj v w) :
    p.toSubgraph.Adj v w := by
  let b := subgraphIndices a y z p.toSubgraph
  have hb := cycle_indices_twoRegular h hp
  have hab : b ⊆ a := subgraphIndices_subset _
  have heq : incidenceGraph b y z = p.toSubgraph.spanningCoe := incidence_subgraphIndices _
  have h2 := hp.ncard_neighborSet_toSubgraph_eq_two hv
  have hnb : ((incidenceGraph b y z).neighborSet v).Nonempty := by
    rw [heq]
    exact Set.nonempty_of_ncard_ne_zero (by change (p.toSubgraph.neighborSet v).ncard ≠ 0; rw [h2]; decide)
  obtain ⟨q,hq⟩ := hnb
  have hq' : (incidenceGraph b y z).Adj v q := hq
  suffices hbAdj : (incidenceGraph b y z).Adj v w by
    rw [heq] at hbAdj
    exact hbAdj
  cases v with
  | inl r =>
    cases q with
    | inl q => exact False.elim hq'
    | inr q =>
      cases w with
      | inl w => exact False.elim hadj
      | inr c =>
        obtain ⟨j,hj,hjy,_⟩ := incidence_adj_left_right.mp hq'
        obtain ⟨i,hai,hiy,hiz⟩ := incidence_adj_left_right.mp hadj
        have hbi : i ∈ b := by
          by_contra hni
          exact (hi b hab hb i hai hni).1 (Finset.mem_image.mpr ⟨j,hj,hjy.trans hiy.symm⟩)
        exact incidence_adj_left_right.mpr ⟨i,hbi,hiy,hiz⟩
  | inr c =>
    cases q with
    | inl q =>
      cases w with
      | inl r =>
        obtain ⟨j,hj,_,hjz⟩ := incidence_adj_right_left.mp hq'
        obtain ⟨i,hai,hiy,hiz⟩ := incidence_adj_right_left.mp hadj
        have hbi : i ∈ b := by
          by_contra hni
          exact (hi b hab hb i hai hni).2 (Finset.mem_image.mpr ⟨j,hj,hjz.trans hiz.symm⟩)
        exact incidence_adj_right_left.mpr ⟨i,hbi,hiy,hiz⟩
      | inr w => exact False.elim hadj
    | inr q => exact False.elim hq'

theorem cycle_component_isolated (h : Conditions a x y z) (hi : CoresIsolated a y z)
    {p : (incidenceGraph a y z).Walk u u} (hp : p.IsCycle) :
    (incidenceGraph a y z).Reachable u v ↔ v ∈ p.support := by
  constructor
  · rintro ⟨q⟩
    have preserve {r s : RankVertex} (q : (incidenceGraph a y z).Walk r s) :
        r ∈ p.support → s ∈ p.support := by
      induction q with
      | nil => exact id
      | cons hadj _ ih =>
        intro hr
        apply ih
        exact (p.mem_verts_toSubgraph).mp (cycle_incidence_adj_closed h hi hp hr hadj).snd_mem
    exact preserve q (p.start_mem_support)
  · intro hv
    exact (p.takeUntil v hv).reachable

end Isolation

theorem coresIsolated_of_list {s : List (Fin 3 → ℕ)} {b c : ℕ}
    (hs : IsIncreasing₂ s) (hr : InRectangle 4 b c s)
    (a : Finset (Fin s.length)) :
    CoresIsolated a (Coord s 1) (Coord s 2) :=
  isolate_of_cycleMix (conditions_of_list hs hr a) (no_triangle_of_list hs a)
    (fun q _ hq =>
      cycleMix_of_noExceptional (conditions_of_list hs hr q) hq (noExceptional_of_core hs hr q hq))

#print axioms incidence_subgraphIndices
#print axioms cycle_indices_twoRegular
#print axioms cycle_component_isolated
#print axioms coresIsolated_of_list

end GowersLongWidthFour
