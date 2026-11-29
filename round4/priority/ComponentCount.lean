import IncidenceBridge
import RectangularCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Finite occupied incidence graphs and summation over their components. -/

namespace GowersLongWidthFour

open Finset SimpleGraph
open scoped BigOperators
open GowersLongRectangular

section FiniteGraph

variable {ι : Type*}
variable {a : Finset ι} {x y z : ι → ℕ}

/-- Finite support of the row–column incidence graph. -/
def occupiedRanks (a : Finset ι) (y z : ι → ℕ) : Finset RankVertex :=
  (a.image y).disjSum (a.image z)

abbrev OccupiedRank (a : Finset ι) (y z : ι → ℕ) :=
  ↥(occupiedRanks a y z)

def occupiedGraph (a : Finset ι) (y z : ι → ℕ) : SimpleGraph (OccupiedRank a y z) :=
  (incidenceGraph a y z).induce (↑(occupiedRanks a y z) : Set RankVertex)

@[simp] theorem inl_mem_occupiedRanks {r : ℕ} :
    Sum.inl r ∈ occupiedRanks a y z ↔ r ∈ a.image y :=
  Finset.inl_mem_disjSum

@[simp] theorem inr_mem_occupiedRanks {c : ℕ} :
    Sum.inr c ∈ occupiedRanks a y z ↔ c ∈ a.image z :=
  Finset.inr_mem_disjSum

theorem incidence_adj_mem_occupiedRanks {v w : RankVertex} (h : (incidenceGraph a y z).Adj v w) :
    v ∈ occupiedRanks a y z ∧ w ∈ occupiedRanks a y z := by
  cases v with
  | inl r =>
    cases w with
    | inl _ => exact False.elim h
    | inr c =>
      obtain ⟨i,hi,hy,hz⟩ := incidence_adj_left_right.mp h
      exact ⟨inl_mem_occupiedRanks.mpr (Finset.mem_image.mpr ⟨i,hi,hy⟩),
        inr_mem_occupiedRanks.mpr (Finset.mem_image.mpr ⟨i,hi,hz⟩)⟩
  | inr c =>
    cases w with
    | inl r =>
      obtain ⟨i,hi,hy,hz⟩ := incidence_adj_right_left.mp h
      exact ⟨inr_mem_occupiedRanks.mpr (Finset.mem_image.mpr ⟨i,hi,hz⟩),
        inl_mem_occupiedRanks.mpr (Finset.mem_image.mpr ⟨i,hi,hy⟩)⟩
    | inr _ => exact False.elim h

private def rowOf (i : ↥a) : OccupiedRank a y z :=
  ⟨Sum.inl (y i), inl_mem_occupiedRanks.mpr (mem_image_of_mem _ i.prop)⟩

private def colOf (i : ↥a) : OccupiedRank a y z :=
  ⟨Sum.inr (z i), inr_mem_occupiedRanks.mpr (mem_image_of_mem _ i.prop)⟩

private def edgeOf (i : ↥a) : (occupiedGraph a y z).edgeSet :=
  ⟨s(rowOf i, colOf i), incidence_adj_at_index i.prop⟩

/-- An occupied cell corresponds to a unique active index. -/
noncomputable def occupiedEdgesEquiv (h : Conditions a x y z) :
    ↥a ≃ (occupiedGraph a y z).edgeSet :=
  Equiv.ofBijective edgeOf <| by
    constructor
    · intro i j hij
      have h' := congrArg Subtype.val hij
      change s(rowOf (y := y) (z := z) i, colOf i) =
        s(rowOf (y := y) (z := z) j, colOf j) at h'
      rcases Sym2.eq_iff.mp h' with he | he
      · exact Subtype.ext <| index_eq_of_same_cell h i.prop j.prop
          (Sum.inl.inj (congrArg Subtype.val he.1)) (Sum.inr.inj (congrArg Subtype.val he.2))
      · exact False.elim (Sum.inl_ne_inr (congrArg Subtype.val he.1))
    · rintro ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        change (incidenceGraph a y z).Adj u.val v.val at he
        obtain ⟨u,hu⟩ := u
        obtain ⟨v,hv⟩ := v
        cases u with
        | inl r =>
          cases v with
          | inl v => exact False.elim he
          | inr c =>
            obtain ⟨i,hi,hy,hz⟩ := incidence_adj_left_right.mp he
            refine ⟨⟨i,hi⟩, Subtype.ext ?_⟩
            have hY : rowOf (y := y) (z := z) (⟨i,hi⟩ : ↥a) = ⟨Sum.inl r,hu⟩ :=
              Subtype.ext (congrArg Sum.inl hy)
            have hZ : colOf (y := y) (z := z) (⟨i,hi⟩ : ↥a) = ⟨Sum.inr c,hv⟩ :=
              Subtype.ext (congrArg Sum.inr hz)
            exact Sym2.eq_iff.mpr (Or.inl ⟨hY,hZ⟩)
        | inr c =>
          cases v with
          | inl r =>
            obtain ⟨i,hi,hy,hz⟩ := incidence_adj_right_left.mp he
            refine ⟨⟨i,hi⟩, Subtype.ext ?_⟩
            have hY : rowOf (y := y) (z := z) (⟨i,hi⟩ : ↥a) = ⟨Sum.inl r,hv⟩ :=
              Subtype.ext (congrArg Sum.inl hy)
            have hZ : colOf (y := y) (z := z) (⟨i,hi⟩ : ↥a) = ⟨Sum.inr c,hu⟩ :=
              Subtype.ext (congrArg Sum.inr hz)
            exact Sym2.eq_iff.mpr (Or.inr ⟨hY,hZ⟩)
          | inr v => exact False.elim he

theorem occupiedGraph_tree_card (h : Conditions a x y z)
    (ht : (occupiedGraph a y z).IsTree) :
    a.card + 1 = (a.image y).card + (a.image z).card := by
  classical
  let _ : Fintype (occupiedGraph a y z).edgeSet := Fintype.ofFinite _
  have hedge := Fintype.card_congr (occupiedEdgesEquiv h)
  have hc := ht.card_edgeFinset
  rw [SimpleGraph.edgeFinset, Set.toFinset_card, ← hedge, Fintype.card_coe, Fintype.card_coe,
    occupiedRanks, Finset.card_disjSum] at hc
  exact hc

theorem occupiedGraph_reachable_iff {v w : OccupiedRank a y z} :
    (occupiedGraph a y z).Reachable v w ↔ (incidenceGraph a y z).Reachable v.val w.val := by
  constructor
  · exact fun h => h.map (SimpleGraph.Embedding.induce _).toHom
  · rintro ⟨p⟩
    have walk_support_occupied {r s : RankVertex} (q : (incidenceGraph a y z).Walk r s)
        (hr : r ∈ occupiedRanks a y z) : ∀ u ∈ q.support, u ∈ occupiedRanks a y z := by
      induction q with
      | nil => simpa using hr
      | cons h q ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact fun u hu => hu.elim (fun h' => h'.symm ▸ hr)
          (fun hu' => ih (incidence_adj_mem_occupiedRanks h).2 u hu')
    exact (p.induce _ (walk_support_occupied p v.prop)).reachable

end FiniteGraph

section Components

variable {ι : Type*}
variable {a : Finset ι} {y z : ι → ℕ}

/-- Active triples in the component reached from a root rank. -/
noncomputable def componentIndices (a : Finset ι) (y z : ι → ℕ) (u : RankVertex) : Finset ι := by
  classical
  exact a.filter fun i => (incidenceGraph a y z).Reachable u (Sum.inl (y i))

@[simp] theorem mem_componentIndices {u : RankVertex} {i : ι} :
    i ∈ componentIndices a y z u ↔ i ∈ a ∧ (incidenceGraph a y z).Reachable u (Sum.inl (y i)) := by
  classical
  simp [componentIndices]

theorem componentIndices_subset (u : RankVertex) :
    componentIndices a y z u ⊆ a := fun _ hi => (mem_componentIndices.mp hi).1

theorem adj_in_componentIndices {u v w : RankVertex} (hv : (incidenceGraph a y z).Reachable u v)
    (hvw : (incidenceGraph a y z).Adj v w) :
    (incidenceGraph (componentIndices a y z u) y z).Adj v w := by
  cases v with
  | inl r =>
    cases w with
    | inl _ => exact False.elim hvw
    | inr c =>
      obtain ⟨i,hi,hy,hz⟩ := incidence_adj_left_right.mp hvw
      exact incidence_adj_left_right.mpr ⟨i,mem_componentIndices.mpr ⟨hi,hy.symm ▸ hv⟩,hy,hz⟩
  | inr c =>
    cases w with
    | inl r =>
      obtain ⟨i,hi,hy,hz⟩ := incidence_adj_right_left.mp hvw
      exact incidence_adj_right_left.mpr
        ⟨i,mem_componentIndices.mpr ⟨hi,hy.symm ▸ hv.trans hvw.reachable⟩,hy,hz⟩
    | inr _ => exact False.elim hvw

theorem reachable_in_componentIndices {u v : RankVertex}
    (h : (incidenceGraph a y z).Reachable u v) :
    (incidenceGraph (componentIndices a y z u) y z).Reachable u v := by
  obtain ⟨p⟩ := h
  have aux {v w : RankVertex} (p : (incidenceGraph a y z).Walk v w)
      (hv : (incidenceGraph a y z).Reachable u v) :
      (incidenceGraph (componentIndices a y z u) y z).Reachable v w := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons e _ ih =>
      exact (adj_in_componentIndices hv e).reachable.trans (ih (hv.trans e.reachable))
  exact aux p SimpleGraph.Reachable.rfl

private theorem reachable_of_occupied_componentIndices {u v : RankVertex}
    (hv : v ∈ occupiedRanks (componentIndices a y z u) y z) :
    (incidenceGraph a y z).Reachable u v := by
  cases v with
  | inl r =>
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (inl_mem_occupiedRanks.mp hv)
    exact (mem_componentIndices.mp hi).2
  | inr c =>
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (inr_mem_occupiedRanks.mp hv)
    obtain ⟨ha,hir⟩ := mem_componentIndices.mp hi
    exact hir.trans (incidence_adj_at_index ha).reachable

theorem componentIndices_connected {u : RankVertex} (hn : (componentIndices a y z u).Nonempty) :
    (occupiedGraph (componentIndices a y z u) y z).Connected := by
  obtain ⟨i,hi⟩ := hn
  let _ : Nonempty (OccupiedRank (componentIndices a y z u) y z) := ⟨rowOf ⟨i,hi⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro v w
  apply occupiedGraph_reachable_iff.mpr
  exact (reachable_in_componentIndices (reachable_of_occupied_componentIndices v.prop)).symm.trans
    (reachable_in_componentIndices (reachable_of_occupied_componentIndices w.prop))

theorem componentIndices_image_disjoint [DecidableEq ι] (u : RankVertex) :
    let s := componentIndices a y z u
    Disjoint (s.image y) ((a \ s).image y) ∧ Disjoint (s.image z) ((a \ s).image z) := by
  intro s
  constructor
  · apply Finset.disjoint_left.mpr
    intro r hr hs
    obtain ⟨i,hi,hiy⟩ := Finset.mem_image.mp hr
    obtain ⟨j,hj,hjy⟩ := Finset.mem_image.mp hs
    obtain ⟨hja,hjs⟩ := Finset.mem_sdiff.mp hj
    exact hjs (mem_componentIndices.mpr ⟨hja, (hiy.trans hjy.symm) ▸ (mem_componentIndices.mp hi).2⟩)
  · apply Finset.disjoint_left.mpr
    intro c hc hs
    obtain ⟨i,hi,hiz⟩ := Finset.mem_image.mp hc
    obtain ⟨j,hj,hjz⟩ := Finset.mem_image.mp hs
    obtain ⟨hja,hjs⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hia,hir⟩ := mem_componentIndices.mp hi
    have hreach := hir.trans (incidence_adj_at_index hia).reachable
    have hjr : (incidenceGraph a y z).Reachable u (Sum.inr (z j)) :=
      (hiz.trans hjz.symm) ▸ hreach
    exact hjs (mem_componentIndices.mpr ⟨hja,hjr.trans (incidence_adj_at_index hja).reachable.symm⟩)

/-- A rectangular estimate on occupied connected restrictions yields the estimate on the whole set. -/
theorem rectangular_of_connected_restrictions
    (h : ∀ b ⊆ a, b.Nonempty → (occupiedGraph b y z).Connected →
      Rectangular b.card (b.image y).card (b.image z).card) :
    Rectangular a.card (a.image y).card (a.image z).card := by
  classical
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    by_cases hn : a.Nonempty
    · obtain ⟨i,hi⟩ := hn
      let b := componentIndices a y z (Sum.inl (y i))
      let c := a \ b
      have hba : b ⊆ a := componentIndices_subset _
      have hiB : i ∈ b := mem_componentIndices.mpr ⟨hi,SimpleGraph.Reachable.rfl⟩
      have hb := h b hba ⟨i,hiB⟩ (componentIndices_connected ⟨i,hiB⟩)
      have hca : c ⊂ a := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
        intro heq
        have hic : i ∈ c := heq.symm ▸ hi
        exact (Finset.mem_sdiff.mp hic).2 hiB
      have hc := ih c hca
        (fun d hd hn hconn => h d (hd.trans (le_of_lt hca)) hn hconn)
      obtain ⟨hdy,hdz⟩ := componentIndices_image_disjoint (a := a) (y := y) (z := z) (Sum.inl (y i))
      have hcB : Disjoint b c := Finset.disjoint_sdiff
      have hUnion : b ∪ c = a := Finset.union_sdiff_of_subset hba
      rw [← hUnion, Finset.image_union, Finset.image_union, Finset.card_union_of_disjoint hcB,
        Finset.card_union_of_disjoint hdy, Finset.card_union_of_disjoint hdz]
      exact rectangular_add hb hc
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [he, Rectangular]

end Components

#print axioms occupiedEdgesEquiv
#print axioms occupiedGraph_tree_card
#print axioms rectangular_of_connected_restrictions

end GowersLongWidthFour
