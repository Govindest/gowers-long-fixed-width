import RectangularAssembly
import TreeTripod

/-! Relate the structural graph predicate to the incidence fiber counts. -/

namespace GowersLongWidthFour

open SimpleGraph GowersLongTree

variable {ι : Type*} {a : Finset ι} {x y z : ι → ℕ}

theorem occupied_branch_iff (v : OccupiedRank a y z) :
    Branch (occupiedGraph a y z) v ↔
      3 ≤ ((incidenceGraph a y z).neighborSet v.val).ncard := by
  have hf := finite_neighborSet_incidence a y z v.val
  have hh := Set.two_lt_ncard_iff hf
  constructor
  · rintro ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩
    exact hh.mpr ⟨p.val,q.val,r.val,hp,hq,hr,fun h => hpq (Subtype.ext h),
      fun h => hpr (Subtype.ext h),fun h => hqr (Subtype.ext h)⟩
  · intro h
    obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := hh.mp h
    have hp' : p ∈ occupiedRanks a y z := (incidence_adj_mem_occupiedRanks hp).2
    have hq' : q ∈ occupiedRanks a y z := (incidence_adj_mem_occupiedRanks hq).2
    have hr' : r ∈ occupiedRanks a y z := (incidence_adj_mem_occupiedRanks hr).2
    exact ⟨⟨p,hp'⟩,⟨q,hq'⟩,⟨r,hr'⟩,hp,hq,hr,fun h => hpq (congrArg Subtype.val h),
      fun h => hpr (congrArg Subtype.val h),fun h => hqr (congrArg Subtype.val h)⟩

theorem occupied_no_adjacent_branches (h : Conditions a x y z)
    {v w : OccupiedRank a y z} (hv : Branch (occupiedGraph a y z) v)
    (hw : Branch (occupiedGraph a y z) w) :
    ¬ (occupiedGraph a y z).Adj v w := by
  intro he
  have hsum := incidence_adj_degree_sum h
    (show (incidenceGraph a y z).Adj v.val w.val from he)
  have hv' := (occupied_branch_iff v).mp hv
  have hw' := (occupied_branch_iff w).mp hw
  omega

def NoThreeBranches {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v w u, Branch G v → Branch G w → Branch G u →
    v ≠ w → v ≠ u → w ≠ u → False

private theorem sideBound_from_embedding (a : Finset ι) (f : ι → ℕ)
    {V : Type*} (G : SimpleGraph V)
    (emb : {r : ℕ // r ∈ a.image f} ↪ V)
    (h : ∀ r : {r : ℕ // r ∈ a.image f},
      (a.filter fun i => f i = r.val).card = 3 → Branch G (emb r))
    (hn : NoThreeBranches G) : sideBranchBound a f := by
  classical
  by_contra hbad
  unfold sideBranchBound at hbad
  obtain ⟨r,s,t,hr,hs,ht,hrs,hrt,hst⟩ := Finset.two_lt_card_iff.mp (by omega :
    2 < ((a.image f).filter fun r => (a.filter fun j => f j = r).card = 3).card)
  let rr := emb ⟨r,(Finset.mem_filter.mp hr).1⟩
  let ss := emb ⟨s,(Finset.mem_filter.mp hs).1⟩
  let tt := emb ⟨t,(Finset.mem_filter.mp ht).1⟩
  exact hn rr ss tt (h _ (Finset.mem_filter.mp hr).2) (h _ (Finset.mem_filter.mp hs).2)
    (h _ (Finset.mem_filter.mp ht).2)
    (fun he => hrs (congrArg Subtype.val (emb.injective he)))
    (fun he => hrt (congrArg Subtype.val (emb.injective he)))
    (fun he => hst (congrArg Subtype.val (emb.injective he)))

theorem sideBranchBound_of_noThree (h : Conditions a x y z)
    (hn : NoThreeBranches (occupiedGraph a y z)) :
    sideBranchBound a y ∧ sideBranchBound a z := by
  let embY : {r : ℕ // r ∈ a.image y} ↪ OccupiedRank a y z :=
    ⟨fun r => ⟨Sum.inl r.val, inl_mem_occupiedRanks.mpr r.prop⟩,
      fun _ _ he => Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))⟩
  let embZ : {c : ℕ // c ∈ a.image z} ↪ OccupiedRank a y z :=
    ⟨fun c => ⟨Sum.inr c.val, inr_mem_occupiedRanks.mpr c.prop⟩,
      fun _ _ he => Subtype.ext (Sum.inr.inj (congrArg Subtype.val he))⟩
  constructor
  · apply sideBound_from_embedding a y _ embY _ hn
    intro r hr
    apply (occupied_branch_iff _).mpr
    change 3 ≤ ((incidenceGraph a y z).neighborSet (Sum.inl r.val)).ncard
    rw [ncard_neighborSet_incidence_row h,hr]
  · apply sideBound_from_embedding a z _ embZ _ hn
    intro c hc
    apply (occupied_branch_iff _).mpr
    change 3 ≤ ((incidenceGraph a y z).neighborSet (Sum.inr c.val)).ncard
    rw [ncard_neighborSet_incidence_col h,hc]

#print axioms occupied_branch_iff
#print axioms occupied_no_adjacent_branches
#print axioms sideBranchBound_of_noThree

end GowersLongWidthFour
