import ComponentHandshake
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Isolation of two branch vertices at distance two, directly from chronology. -/

namespace GowersLongWidthFour

open Finset SimpleGraph

variable {ι : Type*} {a : Finset ι} {x y z : ι → ℕ}

/-- At a shared column, the other point's label is absent from the given row. -/
private theorem label_not_in_row (h : Conditions a x y z)
    {i j : ι} (hi : i ∈ a) (hj : j ∈ a) (hne : i ≠ j) (hz : z j = z i) :
    x j ∉ (fiber a y i).image x := by
  classical
  intro hj'
  obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hj'
  obtain ⟨ha,hy⟩ := (mem_fiber a y i p).mp hp
  by_cases he : p = i
  · subst p
    have hTie := h.zTie j hj i hi hne.symm hz
    unfold Align at hTie
    omega
  · exact diff_slices h ha hi hj he hne.symm hy hz hpx

private theorem rowLabels_eq_erase (h : Conditions a x y z)
    {i j : ι} (hi : i ∈ a) (hj : j ∈ a) (hne : i ≠ j) (hz : z j = z i)
    (hdeg : (fiber a y i).card = 3) :
    (fiber a y i).image x = (Icc 1 4).erase (x j) := by
  classical
  have hSub : (fiber a y i).image x ⊆ (Icc 1 4).erase (x j) := by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    refine Finset.mem_erase.mpr ⟨?_,h.xBounds p ((mem_fiber a y i p).mp hp).1⟩
    intro he
    exact label_not_in_row h hi hj hne hz (Finset.mem_image.mpr ⟨p,hp,he⟩)
  apply Finset.eq_of_subset_of_card_le hSub
  rw [Finset.card_erase_of_mem (h.xBounds j hj), Finset.card_image_of_injOn, hdeg]
  · decide
  · intro p hp q hq he
    by_contra hne'
    obtain ⟨ha,hy⟩ := (mem_fiber a y i p).mp hp
    obtain ⟨hb,hz⟩ := (mem_fiber a y i q).mp hq
    have hTie := h.yTie p ha q hb hne' (hy.trans hz.symm)
    unfold Align at hTie
    omega

private theorem point_with_label_in_row {i : ι} {d : ℕ}
    (h : d ∈ (fiber a y i).image x) : ∃ k ∈ a, y k = y i ∧ x k = d := by
  obtain ⟨k,hk,hxk⟩ := Finset.mem_image.mp h
  obtain ⟨ha,hy⟩ := (mem_fiber a y i k).mp hk
  exact ⟨k,ha,hy,hxk⟩

private theorem shared_column_label_of_full_row (h : Conditions a x y z)
    {i k p : ι} {d : ℕ} (hk : k ∈ a) (hp : p ∈ a) (hkp : k ≠ p)
    (hy : y k = y i) (hz : z p = z k)
    (hlabels : (fiber a y i).image x = (Icc 1 4).erase d) :
    x p = d := by
  have hn := label_not_in_row h hk hp hkp hz
  rw [fiber_eq a y hy, hlabels] at hn
  by_contra hne
  exact hn (Finset.mem_erase.mpr ⟨hne,h.xBounds p hp⟩)

/-- If two degree-three rows share a column, every other column meeting either
row has only a single edge. -/
theorem distance_two_branch_other_columns_are_leaves
    (h : Conditions a x y z) (ht : NoMajorityTriangle a x y z)
    {i j : ι} (hi : i ∈ a) (hj : j ∈ a) (hy : y i < y j) (hz : z i = z j)
    (hdegI : (fiber a y i).card = 3) (hdegJ : (fiber a y j).card = 3)
    {k : ι} (hk : k ∈ a) (hky : y k = y i ∨ y k = y j) (hkz : z k ≠ z i) :
    (fiber a z k).card = 1 := by
  classical
  have hij : i ≠ j := fun he => by simp [he] at hy
  have hXtie := h.zTie i hi j hj hij hz
  have hXij : x i < x j := by unfold Align at hXtie; omega
  have hI := rowLabels_eq_erase h hi hj hij hz.symm hdegI
  have hJ := rowLabels_eq_erase h hj hi hij.symm hz hdegJ
  have hsucc : x j = x i + 1 := by
    by_contra hne
    let d := x i + 1
    have hdI := Finset.mem_Icc.mp (h.xBounds i hi)
    have hdJ := Finset.mem_Icc.mp (h.xBounds j hj)
    have hd : d ∈ Icc 1 4 := Finset.mem_Icc.mpr (by dsimp [d]; omega)
    have hdI' : d ∈ (fiber a y i).image x := by
      rw [hI]; exact Finset.mem_erase.mpr ⟨by dsimp [d]; omega,hd⟩
    have hdJ' : d ∈ (fiber a y j).image x := by
      rw [hJ]; exact Finset.mem_erase.mpr ⟨by dsimp [d]; omega,hd⟩
    obtain ⟨p,hp,hpy,hpx⟩ := point_with_label_in_row hdI'
    obtain ⟨q,hq,hqy,hqx⟩ := point_with_label_in_row hdJ'
    have hpI : p ≠ i := fun he => by rw [he] at hpx; dsimp [d] at hpx; omega
    have hqJ : q ≠ j := fun he => by rw [he] at hqx; dsimp [d] at hqx; omega
    have hpq : p ≠ q := fun he => by rw [he] at hpy; omega
    have hTp := h.yTie p hp i hi hpI hpy
    have hTq := h.yTie q hq j hj hqJ hqy
    have hTpq := h.xTie p hp q hq hpq (hpx.trans hqx.symm)
    dsimp [d] at hpx hqx
    unfold Align at hTp hTq hTpq
    omega
  have hki : k ≠ i := fun he => hkz (congrArg z he)
  have hkj : k ≠ j := fun he => hkz ((congrArg z he).trans hz.symm)
  have hEq : fiber a z k = {k} := by
    ext p
    constructor
    · intro hp'
      obtain ⟨hp,hpz⟩ := (mem_fiber a z k p).mp hp'
      apply Finset.mem_singleton.mpr
      by_contra hpk
      have hpkTie := h.zTie p hp k hk hpk hpz
      rcases hky with hky | hky
      · have hpx := shared_column_label_of_full_row h hk hp (fun he => hpk he.symm) hky hpz hI
        have hkITie := h.yTie k hk i hi hki hky
        have hpj : p ≠ j := fun he => hkz (hpz.symm.trans ((congrArg z he).trans hz.symm))
        have hpjTie := h.xTie p hp j hj hpj hpx
        unfold Align at hpkTie hkITie hpjTie
        have hkIneq : x k ≠ x i := by omega
        have hkJneq : x k ≠ x j := by omega
        have hklow : x k < x i := by omega
        have hdk : x k ∈ (Icc 1 4).erase (x i) := Finset.mem_erase.mpr
          ⟨hkIneq,h.xBounds k hk⟩
        obtain ⟨r,hr,hry,hrx⟩ := point_with_label_in_row (hJ.symm ▸ hdk)
        have hkr : k ≠ r := fun he => by rw [he] at hky; omega
        have hrj : r ≠ j := fun he => by rw [he] at hrx; omega
        have hkRTie := h.xTie k hk r hr hkr hrx.symm
        have hrJTie := h.yTie r hr j hj hrj hry
        unfold Align at hkRTie hrJTie
        exact ht r hr i hi p hp
          (Or.inr (Or.inl ⟨by omega,by omega⟩))
          (Or.inl ⟨by omega,by omega⟩)
          (Or.inr (Or.inr ⟨by omega,by omega⟩))
      · have hpx := shared_column_label_of_full_row h hk hp (fun he => hpk he.symm) hky hpz hJ
        have hkJTie := h.yTie k hk j hj hkj hky
        have hpi : p ≠ i := fun he => hkz (hpz.symm.trans (congrArg z he))
        have hpiTie := h.xTie p hp i hi hpi hpx
        unfold Align at hpkTie hkJTie hpiTie
        have hkIneq : x k ≠ x i := by omega
        have hkJneq : x k ≠ x j := by omega
        have hkhigh : x j < x k := by omega
        have hdk : x k ∈ (Icc 1 4).erase (x j) := Finset.mem_erase.mpr
          ⟨hkJneq,h.xBounds k hk⟩
        obtain ⟨r,hr,hry,hrx⟩ := point_with_label_in_row (hI.symm ▸ hdk)
        have hkr : k ≠ r := fun he => by rw [he] at hky; omega
        have hri : r ≠ i := fun he => by rw [he] at hrx; omega
        have hkRTie := h.xTie k hk r hr hkr hrx.symm
        have hrITie := h.yTie r hr i hi hri hry
        unfold Align at hkRTie hrITie
        exact ht j hj r hr p hp
          (Or.inr (Or.inl ⟨by omega,by omega⟩))
          (Or.inr (Or.inr ⟨by omega,by omega⟩))
          (Or.inl ⟨by omega,by omega⟩)
    · intro hp
      obtain rfl := Finset.mem_singleton.mp hp
      exact own_fiber z hk
  simp [hEq]

/-- The two branch vertices meeting one column exhaust all branch vertices in
their component. -/
theorem distance_two_branch_only_rows
    (h : Conditions a x y z) (ht : NoMajorityTriangle a x y z)
    {i j : ι} (hi : i ∈ a) (hj : j ∈ a) (hy : y i < y j) (hz : z i = z j)
    (hdegI : (fiber a y i).card = 3) (hdegJ : (fiber a y j).card = 3)
    {v : RankVertex} (hReach : (incidenceGraph a y z).Reachable (Sum.inl (y i)) v)
    (hBranch : 3 ≤ ((incidenceGraph a y z).neighborSet v).ncard) :
    v = Sum.inl (y i) ∨ v = Sum.inl (y j) := by
  classical
  have hij : i ≠ j := fun he => by simp [he] at hy
  have hcenter : fiber a z i = {i,j} := by
    have hsum := fiber_degree_sum h hi
    have hsub : {i,j} ⊆ fiber a z i := by
      intro k hk
      rcases Finset.mem_insert.mp hk with he | hk
      · rw [he]; exact own_fiber z hi
      · rw [Finset.mem_singleton.mp hk]
        exact (mem_fiber a z i j).mpr ⟨hj,hz.symm⟩
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair hij]
    omega
  let G := incidenceGraph a y z
  change 3 ≤ (G.neighborSet v).ncard at hBranch
  let P : RankVertex → Prop := fun u =>
    u = Sum.inl (y i) ∨ u = Sum.inl (y j) ∨
      G.Adj (Sum.inl (y i)) u ∨ G.Adj (Sum.inl (y j)) u
  have close {u w : RankVertex} (hu : P u) (huw : G.Adj u w) : P w := by
    rcases hu with rfl | rfl | hAdj | hAdj
    · exact Or.inr (Or.inr (Or.inl huw))
    · exact Or.inr (Or.inr (Or.inr huw))
    all_goals
      cases u with
      | inl _ => exact False.elim hAdj
      | inr c =>
        cases w with
        | inr _ => exact False.elim huw
        | inl r =>
          obtain ⟨k,hk,hky,hkz⟩ := incidence_adj_left_right.mp hAdj
          obtain ⟨p,hp,hpy,hpz⟩ := incidence_adj_right_left.mp huw
          have hK : y k = y i ∨ y k = y j := by first | exact Or.inl hky | exact Or.inr hky
          by_cases hcentral : c = z i
          · have hpf : p ∈ fiber a z i := (mem_fiber a z i p).mpr ⟨hp,hpz.trans hcentral⟩
            rw [hcenter] at hpf
            rcases Finset.mem_insert.mp hpf with rfl | hpj
            · exact Or.inl (congrArg Sum.inl hpy.symm)
            · obtain rfl := Finset.mem_singleton.mp hpj
              exact Or.inr (Or.inl (congrArg Sum.inl hpy.symm))
          · have hkNon : z k ≠ z i := fun he => hcentral (hkz.symm.trans he)
            have hKleaf := distance_two_branch_other_columns_are_leaves h ht hi hj hy hz
              hdegI hdegJ hk hK hkNon
            have hSub : {k} ⊆ fiber a z k := Finset.singleton_subset_iff.mpr (own_fiber z hk)
            have hEq : {k} = fiber a z k := Finset.eq_of_subset_of_card_le hSub (by simp [hKleaf])
            have hpf : p ∈ fiber a z k := (mem_fiber a z k p).mpr ⟨hp,hpz.trans hkz.symm⟩
            rw [← hEq] at hpf
            obtain rfl := Finset.mem_singleton.mp hpf
            rcases hK with hK | hK
            · exact Or.inl (congrArg Sum.inl (hpy.symm.trans hK))
            · exact Or.inr (Or.inl (congrArg Sum.inl (hpy.symm.trans hK)))
  have path_closed {u w : RankVertex} (q : G.Walk u w) (hu : P u) : P w := by
    induction q with
    | nil => exact hu
    | cons hadj _ ih => exact ih (close hu hadj)
  rcases hReach with ⟨q⟩
  rcases path_closed q (Or.inl rfl) with hP | hP | hP | hP
  · exact Or.inl hP
  · exact Or.inr hP
  · have hsum := incidence_adj_degree_sum h hP
    rw [ncard_neighborSet_incidence_row h] at hsum
    change (fiber a y i).card + ((G.neighborSet v)).ncard ≤ 5 at hsum
    omega
  · have hsum := incidence_adj_degree_sum h hP
    rw [ncard_neighborSet_incidence_row h] at hsum
    change (fiber a y j).card + ((G.neighborSet v)).ncard ≤ 5 at hsum
    omega

private theorem branch_rows_sharing_column
    (h : Conditions a x y z) (ht : NoMajorityTriangle a x y z) {r s c : ℕ}
    (hn : r ≠ s)
    (hR : (incidenceGraph a y z).Adj (Sum.inl r) (Sum.inr c))
    (hS : (incidenceGraph a y z).Adj (Sum.inl s) (Sum.inr c))
    (hdR : ((incidenceGraph a y z).neighborSet (Sum.inl r)).ncard = 3)
    (hdS : ((incidenceGraph a y z).neighborSet (Sum.inl s)).ncard = 3)
    {v : RankVertex} (hReach : (incidenceGraph a y z).Reachable (Sum.inl r) v)
    (hBranch : 3 ≤ ((incidenceGraph a y z).neighborSet v).ncard) :
    v = Sum.inl r ∨ v = Sum.inl s := by
  obtain ⟨i,hi,hiy,hiz⟩ := incidence_adj_left_right.mp hR
  obtain ⟨j,hj,hjy,hjz⟩ := incidence_adj_left_right.mp hS
  have hid : (fiber a y i).card = 3 := by
    rw [← hiy, ncard_neighborSet_incidence_row h] at hdR
    exact hdR
  have hjd : (fiber a y j).card = 3 := by
    rw [← hjy, ncard_neighborSet_incidence_row h] at hdS
    exact hdS
  rcases lt_or_gt_of_ne hn with he | he
  · have hW : (incidenceGraph a y z).Reachable (Sum.inl (y i)) v := by simpa [hiy] using hReach
    have hout := distance_two_branch_only_rows h ht hi hj (by omega)
      (hiz.trans hjz.symm) hid hjd hW hBranch
    simpa [hiy,hjy] using hout
  · have hW : (incidenceGraph a y z).Reachable (Sum.inl (y j)) v := by
      simpa [hjy] using (hS.reachable.trans hR.symm.reachable).trans hReach
    have hout := distance_two_branch_only_rows h ht hj hi (by omega)
      (hjz.trans hiz.symm) hjd hid hW hBranch
    simpa [hiy,hjy,or_comm] using hout

def swapRank : RankVertex → RankVertex
  | Sum.inl r => Sum.inr r
  | Sum.inr c => Sum.inl c

@[simp] theorem swapRank_twice (v : RankVertex) : swapRank (swapRank v) = v := by cases v <;> rfl

def swapIncidenceHom (a : Finset ι) (y z : ι → ℕ) :
    incidenceGraph a y z →g incidenceGraph a z y :=
  ⟨swapRank, fun {v w} hadj => by
    cases v <;> cases w <;> try exact False.elim hadj
    · obtain ⟨i,hi,hy,hz⟩ := hadj
      exact ⟨i,hi,hz,hy⟩
    · obtain ⟨i,hi,hy,hz⟩ := hadj
      exact ⟨i,hi,hz,hy⟩⟩

theorem neighborSet_ncard_swapRank (h : Conditions a x y z) (v : RankVertex) :
    ((incidenceGraph a z y).neighborSet (swapRank v)).ncard =
      ((incidenceGraph a y z).neighborSet v).ncard := by
  cases v with
  | inl r =>
    change ((incidenceGraph a z y).neighborSet (Sum.inr r)).ncard = _
    rw [ncard_neighborSet_incidence_col h.swap, ncard_neighborSet_incidence_row h]
  | inr c =>
    change ((incidenceGraph a z y).neighborSet (Sum.inl c)).ncard = _
    rw [ncard_neighborSet_incidence_row h.swap, ncard_neighborSet_incidence_col h]

/-- Two distinct degree-three vertices with a common neighbor exclude a third
branch vertex anywhere in their connected component. -/
theorem branch_pair_of_common_neighbor (h : Conditions a x y z)
    (ht : NoMajorityTriangle a x y z) {u t v w : RankVertex} (hne : u ≠ v)
    (hu : (incidenceGraph a y z).Adj u t) (hv : (incidenceGraph a y z).Adj v t)
    (hdu : ((incidenceGraph a y z).neighborSet u).ncard = 3)
    (hdv : ((incidenceGraph a y z).neighborSet v).ncard = 3)
    (hreach : (incidenceGraph a y z).Reachable u w)
    (hdw : 3 ≤ ((incidenceGraph a y z).neighborSet w).ncard) :
    w = u ∨ w = v := by
  cases t with
  | inl r =>
    cases u with
    | inl _ => exact False.elim hu
    | inr c =>
      cases v with
      | inl _ => exact False.elim hv
      | inr d =>
        let e := swapIncidenceHom a y z
        have hR : (incidenceGraph a z y).Adj (Sum.inl c) (Sum.inr r) := e.map_adj hu
        have hS : (incidenceGraph a z y).Adj (Sum.inl d) (Sum.inr r) := e.map_adj hv
        have hrd : c ≠ d := fun he => hne (congrArg Sum.inr he)
        have hN₁ := (neighborSet_ncard_swapRank h (Sum.inr c)).trans hdu
        have hN₂ := (neighborSet_ncard_swapRank h (Sum.inr d)).trans hdv
        have hW : (incidenceGraph a z y).Reachable (Sum.inl c) (swapRank w) := hreach.map e
        have hWD : 3 ≤ ((incidenceGraph a z y).neighborSet (swapRank w)).ncard :=
          hdw.trans_eq (neighborSet_ncard_swapRank h w).symm
        rcases branch_rows_sharing_column h.swap ht.swap hrd hR hS hN₁ hN₂ hW hWD with hE | hE
        · exact Or.inl (by simpa only [swapRank_twice,
              show swapRank (Sum.inl c) = Sum.inr c from rfl] using congrArg swapRank hE)
        · exact Or.inr (by simpa only [swapRank_twice,
              show swapRank (Sum.inl d) = Sum.inr d from rfl] using congrArg swapRank hE)
  | inr c =>
    cases u with
    | inr _ => exact False.elim hu
    | inl r =>
      cases v with
      | inr _ => exact False.elim hv
      | inl s =>
        exact branch_rows_sharing_column h ht (fun he => hne (congrArg Sum.inl he)) hu hv
          hdu hdv hreach hdw

/-- Removing unused ranks does not change any occupied vertex's degree. -/
theorem occupiedGraph_neighborSet_ncard (v : OccupiedRank a y z) :
    ((occupiedGraph a y z).neighborSet v).ncard =
      ((incidenceGraph a y z).neighborSet v.val).ncard := by
  apply Set.ncard_congr'
  exact
    { toFun := fun w => ⟨w.val.val, w.prop⟩
      invFun := fun w => ⟨⟨w.val, (incidence_adj_mem_occupiedRanks w.prop).2⟩,w.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- In a connected subcubic component containing a third branch, any specified
pair of distinct branch vertices is separated by distance at least three. -/
theorem occupied_branch_distance_of_third (h : Conditions a x y z)
    (ht : NoMajorityTriangle a x y z) (hconn : (occupiedGraph a y z).Connected)
    (hmax : ∀ v : OccupiedRank a y z, ((incidenceGraph a y z).neighborSet v.val).ncard ≤ 3)
    {u v w : OccupiedRank a y z}
    (hu : 3 ≤ ((occupiedGraph a y z).neighborSet u).ncard)
    (hv : 3 ≤ ((occupiedGraph a y z).neighborSet v).ncard)
    (hw : 3 ≤ ((occupiedGraph a y z).neighborSet w).ncard)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    3 ≤ (occupiedGraph a y z).dist u v := by
  rw [occupiedGraph_neighborSet_ncard] at hu hv hw
  let G := occupiedGraph a y z
  have hu' : ((incidenceGraph a y z).neighborSet u.val).ncard = 3 :=
    Nat.le_antisymm (hmax u) hu
  have hv' : ((incidenceGraph a y z).neighborSet v.val).ncard = 3 :=
    Nat.le_antisymm (hmax v) hv
  have noAdj : ¬ G.Adj u v := by
    intro hadj
    have hsum := incidence_adj_degree_sum h (show (incidenceGraph a y z).Adj u.val v.val from hadj)
    omega
  have hdist := (hconn u v).one_lt_dist_of_ne_of_not_adj huv noAdj
  change 1 < G.dist u v at hdist
  by_contra hshort
  change ¬3 ≤ G.dist u v at hshort
  have heq : G.dist u v = 2 := by omega
  obtain ⟨p,hp⟩ := (hconn u v).exists_walk_length_eq_dist
  change p.length = G.dist u v at hp
  rw [heq] at hp
  let t := p.getVert 1
  have hUT : G.Adj u t := by
    simpa [t] using p.adj_getVert_succ (i := 0) (by omega)
  have hVT : G.Adj v t := by
    have hTV := p.adj_getVert_succ (i := 1) (by omega)
    have hEnd : p.getVert 2 = v := hp ▸ p.getVert_length
    simpa [t, hEnd] using hTV.symm
  have hReach := occupiedGraph_reachable_iff.mp (hconn u w)
  have hend := branch_pair_of_common_neighbor h ht (fun he => huv (Subtype.ext he))
    hUT hVT hu' hv' hReach hw
  exact hend.elim (fun he => huw (Subtype.ext he.symm)) (fun he => hvw (Subtype.ext he.symm))

/-- Three distinct branches anywhere in a subcubic occupied component imply
global separation of all pairs of its branch vertices. -/
theorem occupied_branches_separated_of_three (h : Conditions a x y z)
    (ht : NoMajorityTriangle a x y z) (hconn : (occupiedGraph a y z).Connected)
    (hmax : ∀ v : OccupiedRank a y z, ((incidenceGraph a y z).neighborSet v.val).ncard ≤ 3)
    {b c d : OccupiedRank a y z}
    (hb : 3 ≤ ((occupiedGraph a y z).neighborSet b).ncard)
    (hc : 3 ≤ ((occupiedGraph a y z).neighborSet c).ncard)
    (hd : 3 ≤ ((occupiedGraph a y z).neighborSet d).ncard)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {u v : OccupiedRank a y z}
    (hu : 3 ≤ ((occupiedGraph a y z).neighborSet u).ncard)
    (hv : 3 ≤ ((occupiedGraph a y z).neighborSet v).ncard) (hne : u ≠ v) :
    3 ≤ (occupiedGraph a y z).dist u v := by
  classical
  have hthird : (u ≠ b ∧ v ≠ b) ∨ (u ≠ c ∧ v ≠ c) ∨ (u ≠ d ∧ v ≠ d) := by
    by_contra hr
    push Not at hr
    by_cases hub : u = b
    · have huc : u ≠ c := fun he => hbc (hub.symm.trans he)
      have hud : u ≠ d := fun he => hbd (hub.symm.trans he)
      exact hcd ((hr.2.1 huc).symm.trans (hr.2.2 hud))
    · have hvb := hr.1 hub
      by_cases huc : u = c
      · have hud : u ≠ d := fun he => hcd (huc.symm.trans he)
        exact hbd (hvb.symm.trans (hr.2.2 hud))
      · exact hbc (hvb.symm.trans (hr.2.1 huc))
  rcases hthird with ⟨hu',hv'⟩ | ⟨hu',hv'⟩ | ⟨hu',hv'⟩
  · exact occupied_branch_distance_of_third h ht hconn hmax hu hv hb hne hu' hv'
  · exact occupied_branch_distance_of_third h ht hconn hmax hu hv hc hne hu' hv'
  · exact occupied_branch_distance_of_third h ht hconn hmax hu hv hd hne hu' hv'

/-- Failure of either per-side branch bound gives three distinct branch vertices
in the occupied graph. -/
theorem three_occupied_branches_of_large_side (h : Conditions a x y z)
    (hLarge : ¬ (sideBranchBound a y ∧ sideBranchBound a z)) :
    ∃ b c d : OccupiedRank a y z,
      3 ≤ ((occupiedGraph a y z).neighborSet b).ncard ∧
      3 ≤ ((occupiedGraph a y z).neighborSet c).ncard ∧
      3 ≤ ((occupiedGraph a y z).neighborSet d).ncard ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  classical
  have hside : ¬ sideBranchBound a y ∨ ¬ sideBranchBound a z := by
    by_cases hy : sideBranchBound a y
    · exact Or.inr (fun hz => hLarge ⟨hy,hz⟩)
    · exact Or.inl hy
  rcases hside with hY | hZ
  · have hN : 2 < ((a.image y).filter fun r => (a.filter fun j => y j = r).card = 3).card :=
      Nat.lt_of_not_ge hY
    obtain ⟨b,c,d,hb,hc,hd,hbc,hbd,hcd⟩ := Finset.two_lt_card_iff.mp hN
    let makeRank (r : ℕ) (hr : r ∈ a.image y) : OccupiedRank a y z :=
      ⟨Sum.inl r,inl_mem_occupiedRanks.mpr hr⟩
    have bw (r : ℕ) (hr : r ∈ a.image y) (he : (a.filter fun j => y j = r).card = 3) :
        3 ≤ ((occupiedGraph a y z).neighborSet (makeRank r hr)).ncard := by
      rw [occupiedGraph_neighborSet_ncard]
      change 3 ≤ ((incidenceGraph a y z).neighborSet (Sum.inl r)).ncard
      rw [ncard_neighborSet_incidence_row h,he]
    obtain ⟨hb,hbN⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc,hcN⟩ := Finset.mem_filter.mp hc
    obtain ⟨hd,hdN⟩ := Finset.mem_filter.mp hd
    exact ⟨makeRank b hb,makeRank c hc,makeRank d hd,bw b hb hbN,bw c hc hcN,bw d hd hdN,
      fun he => hbc (Sum.inl.inj (congrArg Subtype.val he)),
      fun he => hbd (Sum.inl.inj (congrArg Subtype.val he)),
      fun he => hcd (Sum.inl.inj (congrArg Subtype.val he))⟩
  · have hN : 2 < ((a.image z).filter fun r => (a.filter fun j => z j = r).card = 3).card :=
      Nat.lt_of_not_ge hZ
    obtain ⟨b,c,d,hb,hc,hd,hbc,hbd,hcd⟩ := Finset.two_lt_card_iff.mp hN
    let makeRank (r : ℕ) (hr : r ∈ a.image z) : OccupiedRank a y z :=
      ⟨Sum.inr r,inr_mem_occupiedRanks.mpr hr⟩
    have bw (r : ℕ) (hr : r ∈ a.image z) (he : (a.filter fun j => z j = r).card = 3) :
        3 ≤ ((occupiedGraph a y z).neighborSet (makeRank r hr)).ncard := by
      rw [occupiedGraph_neighborSet_ncard]
      change 3 ≤ ((incidenceGraph a y z).neighborSet (Sum.inr r)).ncard
      rw [ncard_neighborSet_incidence_col h,he]
    obtain ⟨hb,hbN⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc,hcN⟩ := Finset.mem_filter.mp hc
    obtain ⟨hd,hdN⟩ := Finset.mem_filter.mp hd
    exact ⟨makeRank b hb,makeRank c hc,makeRank d hd,bw b hb hbN,bw c hc hcN,bw d hd hdN,
      fun he => hbc (Sum.inr.inj (congrArg Subtype.val he)),
      fun he => hbd (Sum.inr.inj (congrArg Subtype.val he)),
      fun he => hcd (Sum.inr.inj (congrArg Subtype.val he))⟩

#print axioms distance_two_branch_other_columns_are_leaves
#print axioms distance_two_branch_only_rows
#print axioms branch_pair_of_common_neighbor
#print axioms occupied_branches_separated_of_three
#print axioms three_occupied_branches_of_large_side

end GowersLongWidthFour
