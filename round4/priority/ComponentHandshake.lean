import ComponentCount

/-! Handshake bounds and the cycle and star cases for occupied components. -/

namespace GowersLongWidthFour

open Finset SimpleGraph GowersLongRectangular
open scoped BigOperators

variable {ι : Type*}
variable {a : Finset ι} {x y z : ι → ℕ}

/-- Summing all occupied fibers of a rank projection counts each index once. -/
theorem sum_fiber_card_image (a : Finset ι) (f : ι → ℕ) :
    ∑ r ∈ a.image f, (a.filter fun j => f j = r).card = a.card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  exact Finset.filter_eq_self.mpr (fun j hj => Finset.mem_image_of_mem f hj)

/-- If at most two ranks have degree three, their side contributes at most two
to the excess over twice its number of occupied ranks. -/
theorem card_le_of_branch_count (a : Finset ι) (f : ι → ℕ)
    (hmax : ∀ r ∈ a.image f, (a.filter fun j => f j = r).card ≤ 3)
    (hbranch : ((a.image f).filter fun r => (a.filter fun j => f j = r).card = 3).card ≤ 2) :
    a.card ≤ 2 * (a.image f).card + 2 := by
  rw [← sum_fiber_card_image a f]
  calc
    _ ≤ ∑ r ∈ a.image f, (2 + if (a.filter fun j => f j = r).card = 3 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro r hr
      by_cases he : (a.filter fun j => f j = r).card = 3
      · simp [he]
      · simp only [if_neg he, Nat.add_zero]
        have hrBound := hmax r hr
        omega
    _ = 2 * (a.image f).card +
          ((a.image f).filter fun r => (a.filter fun j => f j = r).card = 3).card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [mul_comm]
    _ ≤ _ := Nat.add_le_add_left hbranch _

theorem rectangular_subcubic_tree (h : Conditions a x y z) (ha : a.Nonempty)
    (ht : (occupiedGraph a y z).IsTree)
    (hymax : ∀ r ∈ a.image y, (a.filter fun j => y j = r).card ≤ 3)
    (hzmax : ∀ c ∈ a.image z, (a.filter fun j => z j = c).card ≤ 3)
    (hybranch : ((a.image y).filter fun r => (a.filter fun j => y j = r).card = 3).card ≤ 2)
    (hzbranch : ((a.image z).filter fun c => (a.filter fun j => z j = c).card = 3).card ≤ 2) :
    Rectangular a.card (a.image y).card (a.image z).card := by
  obtain ⟨i,hi⟩ := ha
  have hy : 0 < (a.image y).card := Finset.card_pos.mpr ⟨y i,Finset.mem_image_of_mem y hi⟩
  have hz : 0 < (a.image z).card := Finset.card_pos.mpr ⟨z i,Finset.mem_image_of_mem z hi⟩
  have hcard := occupiedGraph_tree_card h ht
  have hY := card_le_of_branch_count a y hymax hybranch
  have hZ := card_le_of_branch_count a z hzmax hzbranch
  exact rectangular_of_tree hcard (by omega) (by omega) (by omega) (by omega)

theorem incidence_adj_degree_sum (h : Conditions a x y z) {v w : RankVertex}
    (hadj : (incidenceGraph a y z).Adj v w) :
    ((incidenceGraph a y z).neighborSet v).ncard +
      ((incidenceGraph a y z).neighborSet w).ncard ≤ 5 := by
  classical
  cases v with
  | inl r =>
    cases w with
    | inl _ => exact False.elim hadj
    | inr c =>
      obtain ⟨i,hi,rfl,rfl⟩ := incidence_adj_left_right.mp hadj
      rw [ncard_neighborSet_incidence_row h, ncard_neighborSet_incidence_col h]
      exact fiber_degree_sum h hi
  | inr c =>
    cases w with
    | inl r =>
      obtain ⟨i,hi,rfl,rfl⟩ := incidence_adj_right_left.mp hadj
      rw [ncard_neighborSet_incidence_row h, ncard_neighborSet_incidence_col h, Nat.add_comm]
      exact fiber_degree_sum h hi
    | inr _ => exact False.elim hadj

/-- In an occupied connected graph, a simple cycle consumes all indices of the component. -/
theorem twoRegular_of_connected_cycle (h : Conditions a x y z) (hiso : CoresIsolated a y z)
    (hconn : (occupiedGraph a y z).Connected) {u : OccupiedRank a y z}
    {p : (occupiedGraph a y z).Walk u u} (hp : p.IsCycle) :
    TwoRegular a y z := by
  let emb := SimpleGraph.Embedding.induce (G := incidenceGraph a y z)
    (↑(occupiedRanks a y z) : Set RankVertex)
  let q : (incidenceGraph a y z).Walk u.val u.val := p.map emb.toHom
  have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f := emb.toHom) emb.injective).mpr hp
  have heq : subgraphIndices a y z q.toSubgraph = a := by
    apply Finset.Subset.antisymm (subgraphIndices_subset _)
    intro i hi
    let v : OccupiedRank a y z := ⟨Sum.inl (y i),
      inl_mem_occupiedRanks.mpr (Finset.mem_image_of_mem y hi)⟩
    have hv : (incidenceGraph a y z).Reachable u.val v.val :=
      occupiedGraph_reachable_iff.mp (hconn u v)
    have hVs := (cycle_component_isolated h hiso hq).mp hv
    exact mem_subgraphIndices.mpr ⟨hi,cycle_incidence_adj_closed h hiso hq hVs (incidence_adj_at_index hi)⟩
  simpa [heq] using cycle_indices_twoRegular h hq

theorem rectangular_of_connected_cycle (h : Conditions a x y z) (hiso : CoresIsolated a y z)
    (hconn : (occupiedGraph a y z).Connected) {u : OccupiedRank a y z}
    {p : (occupiedGraph a y z).Walk u u} (hp : p.IsCycle) :
    Rectangular a.card (a.image y).card (a.image z).card := by
  classical
  have hreg := twoRegular_of_connected_cycle h hiso hconn hp
  have hy := card_twice_image a y hreg.1
  have hz := card_twice_image a z hreg.2
  exact rectangular_balanced (by omega) (by omega)

private theorem degree_four_reachable (h : Conditions a x y z) {v w : RankVertex}
    (hv : 4 ≤ ((incidenceGraph a y z).neighborSet v).ncard)
    (hw : (incidenceGraph a y z).Reachable v w) : w = v ∨ (incidenceGraph a y z).Adj v w := by
  obtain ⟨p⟩ := hw
  have closed {r s : RankVertex} (q : (incidenceGraph a y z).Walk r s)
      (hr : r = v ∨ (incidenceGraph a y z).Adj v r) :
      s = v ∨ (incidenceGraph a y z).Adj v s := by
    induction q with
    | nil => exact hr
    | @cons r t s hrt _ ih =>
      apply ih
      rcases hr with heq | hrAdj
      · exact Or.inr (heq ▸ hrt)
      · have hle : ((incidenceGraph a y z).neighborSet r).ncard ≤ 1 := by
          have hsum := incidence_adj_degree_sum h hrAdj
          omega
        exact Or.inl ((Set.ncard_le_one_iff (finite_neighborSet_incidence a y z r)).mp
          hle hrt hrAdj.symm)
  exact closed p (Or.inl rfl)

private theorem card_and_support_of_constant_rank (h : Conditions a x y z)
    {r : ℕ} (hr : r ∈ a.image y) (hconst : ∀ r' ∈ a.image y, r' = r) :
    (a.image y).card = 1 ∧ a.card = (a.image z).card := by
  classical
  have hEq : a.image y = {r} := by
    ext s
    exact ⟨fun hs => Finset.mem_singleton.mpr (hconst _ hs),
      fun hs => (Finset.mem_singleton.mp hs).symm ▸ hr⟩
  refine ⟨by simp [hEq], (Finset.card_image_of_injOn ?_).symm⟩
  intro i hi j hj hij
  have hyi := hconst (y i) (Finset.mem_image_of_mem y hi)
  have hyj := hconst (y j) (Finset.mem_image_of_mem y hj)
  exact index_eq_of_same_cell h hi hj (hyi.trans hyj.symm) hij

theorem rectangular_degree_four (h : Conditions a x y z)
    (hconn : (occupiedGraph a y z).Connected) (v : OccupiedRank a y z)
    (hv : 4 ≤ ((incidenceGraph a y z).neighborSet v.val).ncard) :
    Rectangular a.card (a.image y).card (a.image z).card := by
  classical
  obtain ⟨v,hvMem⟩ := v
  change 4 ≤ ((incidenceGraph a y z).neighborSet v).ncard at hv
  have hvwalk : ∀ w ∈ occupiedRanks a y z, (incidenceGraph a y z).Reachable v w :=
    fun w hw => occupiedGraph_reachable_iff.mp (hconn ⟨v,hvMem⟩ ⟨w,hw⟩)
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero
    (show ((incidenceGraph a y z).neighborSet v).ncard ≠ 0 from by omega)
  have hsum := incidence_adj_degree_sum h (show (incidenceGraph a y z).Adj v w from hw)
  have hle4 : ((incidenceGraph a y z).neighborSet v).ncard ≤ 4 := by
    have hpositive : 0 < ((incidenceGraph a y z).neighborSet w).ncard :=
      (Set.ncard_pos (finite_neighborSet_incidence a y z w)).mpr
        ⟨v, (show (incidenceGraph a y z).Adj v w from hw).symm⟩
    omega
  cases v with
  | inl r =>
    have hconst : ∀ r' ∈ a.image y, r' = r := by
      intro r' hr'
      rcases degree_four_reachable h hv (hvwalk _ (inl_mem_occupiedRanks.mpr hr')) with he | he
      · exact Sum.inl.inj he
      · exact False.elim he
    obtain ⟨hy,hc⟩ := card_and_support_of_constant_rank h (inl_mem_occupiedRanks.mp hvMem) hconst
    have hall : (a.filter fun i => y i = r) = a := Finset.filter_eq_self.mpr
      (fun i hi => hconst (y i) (Finset.mem_image_of_mem y hi))
    rw [ncard_neighborSet_incidence_row h, hall] at hle4
    unfold Rectangular
    rw [hy, ← hc]
    simpa [pow_two] using Nat.mul_le_mul_right a.card hle4
  | inr c =>
    have hconst : ∀ c' ∈ a.image z, c' = c := by
      intro c' hc'
      rcases degree_four_reachable h hv (hvwalk _ (inr_mem_occupiedRanks.mpr hc')) with he | he
      · exact Sum.inr.inj he
      · exact False.elim he
    obtain ⟨hz,hc⟩ := card_and_support_of_constant_rank h.swap (inr_mem_occupiedRanks.mp hvMem) hconst
    have hall : (a.filter fun i => z i = c) = a := Finset.filter_eq_self.mpr
      (fun i hi => hconst (z i) (Finset.mem_image_of_mem z hi))
    rw [ncard_neighborSet_incidence_col h, hall] at hle4
    unfold Rectangular
    rw [hz, ← hc]
    simpa [pow_two] using Nat.mul_le_mul_right a.card hle4

/-- At most two degree-three ranks on a specified side of the incidence graph. -/
def sideBranchBound (a : Finset ι) (f : ι → ℕ) : Prop :=
  ((a.image f).filter fun r => (a.filter fun j => f j = r).card = 3).card ≤ 2

/-- Reduction of the full geometric-mean bound to subcubic trees with at most
two branch vertices on each side. -/
theorem rectangular_of_subcubic_branch_bound (h : Conditions a x y z)
    (hiso : CoresIsolated a y z)
    (hbranch : ∀ b ⊆ a, b.Nonempty → (occupiedGraph b y z).IsTree →
      (∀ v : OccupiedRank b y z, ((incidenceGraph b y z).neighborSet v.val).ncard ≤ 3) →
      sideBranchBound b y ∧ sideBranchBound b z) :
    Rectangular a.card (a.image y).card (a.image z).card := by
  apply rectangular_of_connected_restrictions
  intro b hb hne hconn
  have hB := h.restrict hb
  have hIsoB : CoresIsolated b y z := fun q hq hreg i hi hni =>
    hiso q (hq.trans hb) hreg i (hb hi) hni
  by_cases hfour : ∃ v : OccupiedRank b y z, 4 ≤ ((incidenceGraph b y z).neighborSet v.val).ncard
  · obtain ⟨v,hv⟩ := hfour
    exact rectangular_degree_four hB hconn v hv
  · by_cases htree : (occupiedGraph b y z).IsAcyclic
    · have ht : (occupiedGraph b y z).IsTree := ⟨hconn,htree⟩
      have hmax (v : OccupiedRank b y z) :
          ((incidenceGraph b y z).neighborSet v.val).ncard ≤ 3 := by
        by_contra hv
        exact hfour ⟨v, by omega⟩
      obtain ⟨hy,hz⟩ := hbranch b hb hne ht hmax
      refine rectangular_subcubic_tree hB hne ht ?_ ?_ hy hz
      · intro r hr
        rw [← ncard_neighborSet_incidence_row hB]
        exact hmax ⟨Sum.inl r,inl_mem_occupiedRanks.mpr hr⟩
      · intro c hc
        rw [← ncard_neighborSet_incidence_col hB]
        exact hmax ⟨Sum.inr c,inr_mem_occupiedRanks.mpr hc⟩
    · unfold SimpleGraph.IsAcyclic at htree
      push Not at htree
      obtain ⟨u,p,hp⟩ := htree
      exact rectangular_of_connected_cycle hB hIsoB hconn hp

#print axioms rectangular_subcubic_tree
#print axioms rectangular_of_connected_cycle
#print axioms rectangular_degree_four
#print axioms rectangular_of_subcubic_branch_bound

end GowersLongWidthFour
