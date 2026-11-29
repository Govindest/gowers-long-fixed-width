import TreeTripod

/-! A reachable third branch and a distance-two branch pair force an extended double star. -/

namespace GowersLongTree
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

-- These walk helpers are also useful for other fixed forbidden tree shapes.
private theorem choose_neighbor {v : V} (h : Branch G v) (a b : V) :
    ∃ x, G.Adj v x ∧ x ≠ a ∧ x ≠ b := by
  classical
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := h
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    by_cases hya : y = a <;> by_cases hyb : y = b
  all_goals aesop

private theorem append_arms {u v w : V} {p : G.Walk u v} {r : G.Walk u w}
    (hp : p.IsPath) (hr : r.IsPath)
    (h : ∀ x ∈ p.support, x ∈ r.support → x = u) : (r.reverse.append p).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine hr.reverse.support_nodup.append hp.support_nodup.tail ?_
  rw [List.disjoint_iff_ne]
  intro x hx y hy he
  subst y
  have hxe : x = u := h x (List.mem_of_mem_tail hy) (by simpa using hx)
  subst x
  have hp' := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hp'
  exact hp'.1 hy

/-- In a forest, the middle vertex of any length-two walk between distinct endpoints
occurs on every simple path between those endpoints. -/
private theorem middle_mem_of_adj {u v w : V} (hG : G.IsAcyclic)
    {p : G.Walk u v} (hp : p.IsPath) (hne : u ≠ v) (h1 : G.Adj u w) (h2 : G.Adj v w) :
    w ∈ p.support := by
  let alt : G.Walk u v := .cons h1 (.cons h2.symm .nil)
  have hal : alt.IsPath := by
    simp [alt, Walk.isPath_def, h1.ne, h2.ne', hne]
  have he : alt = p := Subtype.mk.inj
    ((hG.subsingleton_path u v).elim ⟨alt, hal⟩ ⟨p, hp⟩)
  rw [← he]
  simp [alt]

/-- Vertices have orders [extended center, middle, other center, short leaf, long-arm
middle, long-arm tip, other leaf, other leaf]. A bipartition is rows 0,2,5 and
columns 1,3,4,6,7. -/
def ExtendedDoubleStar (G : SimpleGraph V) : Prop :=
  ∃ f : Fin 8 ↪ V, G.Adj (f 0) (f 1) ∧ G.Adj (f 2) (f 1) ∧ G.Adj (f 0) (f 3) ∧
    G.Adj (f 0) (f 4) ∧ G.Adj (f 5) (f 4) ∧ G.Adj (f 2) (f 6) ∧ G.Adj (f 2) (f 7)

private theorem doubleStar_of_arms {u v w : V} (hG : G.IsAcyclic)
    (hu : Branch G u) (hv : Branch G v) (hne : u ≠ v)
    {p : G.Walk u v} {r : G.Walk u w} (hp : p.IsPath) (hr : r.IsPath)
    (hpl : p.length = 2) (hrl : 2 ≤ r.length)
    (hapart : ∀ x ∈ p.support, x ∈ r.support → x = u) :
    ExtendedDoubleStar G := by
  classical
  let base := r.reverse.append p
  have hb : base.IsPath := append_arms hp hr hapart
  have pmem {y : V} (hy : y ∈ p.support) : y ∈ base.support :=
    (r.reverse.mem_support_append_iff p).mpr (Or.inr hy)
  have rmem {y : V} (hy : y ∈ r.support) : y ∈ base.support :=
    (r.reverse.mem_support_append_iff p).mpr (Or.inl (by simpa using hy))
  obtain ⟨l, hul, hlP, hlR⟩ := choose_neighbor hu p.snd r.snd
  have lp : l ∉ p.support := fun h => hlP (hG.eq_snd_of_adj_start hp hul h)
  have lr : l ∉ r.support := fun h => hlR (hG.eq_snd_of_adj_start hr hul h)
  obtain ⟨b, hvb, hbAvoid, _⟩ := choose_neighbor hv base.penultimate base.penultimate
  obtain ⟨c, hvc, hcAvoid, hcb⟩ := choose_neighbor hv base.penultimate b
  have hbb : b ∉ base.support := fun hm => hbAvoid (hG.eq_penultimate_of_adj_end hb hvb hm)
  have hcb' : c ∉ base.support := fun hm => hcAvoid (hG.eq_penultimate_of_adj_end hb hvc hm)
  have lb : l ≠ b := fun he => lp (middle_mem_of_adj hG hp hne hul (he ▸ hvb))
  have lc : l ≠ c := fun he => lp (middle_mem_of_adj hG hp hne hul (he ▸ hvc))
  have pu : p.getVert 1 ≠ u :=
    fun he => (by decide : (1 : ℕ) ≠ 0) ((hp.getVert_eq_start_iff (by omega)).mp he)
  have pv : p.getVert 1 ≠ v :=
    fun he => (by omega : 1 ≠ p.length) ((hp.getVert_eq_end_iff (by omega)).mp he)
  have rn {i : ℕ} (hi : i ≤ 2) (hi0 : 0 < i) : r.getVert i ≠ u :=
    fun he => (Nat.ne_of_gt hi0) ((hr.getVert_eq_start_iff (hi.trans hrl)).mp he)
  have rr {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hij : i ≠ j) :
      r.getVert i ≠ r.getVert j :=
    fun he => hij (hr.getVert_injOn (hi.trans hrl) (hj.trans hrl) he)
  have rP {i : ℕ} (hi : i ≤ 2) (hi0 : 0 < i) {x : V} (hx : x ∈ p.support) :
      r.getVert i ≠ x :=
    fun he => rn hi hi0 (he ▸ hapart x hx (he ▸ r.getVert_mem_support _))
  have lP {x : V} (hx : x ∈ p.support) : l ≠ x :=
    fun he => lp (he.symm ▸ hx)
  have lR {i : ℕ} : l ≠ r.getVert i := fun he => lr (he.symm ▸ r.getVert_mem_support _)
  have bP {x : V} (hx : x ∈ p.support) : b ≠ x :=
    fun he => hbb (he.symm ▸ pmem hx)
  have cP {x : V} (hx : x ∈ p.support) : c ≠ x :=
    fun he => hcb' (he.symm ▸ pmem hx)
  have bR {i : ℕ} : b ≠ r.getVert i := fun he => hbb (he.symm ▸ rmem (r.getVert_mem_support _))
  have cR {i : ℕ} : c ≠ r.getVert i := fun he => hcb' (he.symm ▸ rmem (r.getVert_mem_support _))
  let f : Fin 8 → V := ![u,p.getVert 1,v,l,r.getVert 1,r.getVert 2,b,c]
  have hfi : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp [f] at hij
      exfalso
      first
      | exact hne hij
      | exact hne hij.symm
      | exact pu hij
      | exact pu hij.symm
      | exact pv hij
      | exact pv hij.symm
      | exact lb hij
      | exact lb hij.symm
      | exact lc hij
      | exact lc hij.symm
      | exact hcb hij
      | exact hcb hij.symm
      | exact lR hij
      | exact lR hij.symm
      | exact bR hij
      | exact bR hij.symm
      | exact cR hij
      | exact cR hij.symm
      | exact (lP p.start_mem_support) hij
      | exact (lP p.start_mem_support) hij.symm
      | exact (lP p.end_mem_support) hij
      | exact (lP p.end_mem_support) hij.symm
      | exact (lP (p.getVert_mem_support 1)) hij
      | exact (lP (p.getVert_mem_support 1)) hij.symm
      | exact (bP p.start_mem_support) hij
      | exact (bP p.start_mem_support) hij.symm
      | exact (bP p.end_mem_support) hij
      | exact (bP p.end_mem_support) hij.symm
      | exact (bP (p.getVert_mem_support 1)) hij
      | exact (bP (p.getVert_mem_support 1)) hij.symm
      | exact (cP p.start_mem_support) hij
      | exact (cP p.start_mem_support) hij.symm
      | exact (cP p.end_mem_support) hij
      | exact (cP p.end_mem_support) hij.symm
      | exact (cP (p.getVert_mem_support 1)) hij
      | exact (cP (p.getVert_mem_support 1)) hij.symm
      | exact rn (by decide) (by decide) hij
      | exact rn (by decide) (by decide) hij.symm
      | exact rr (by decide) (by decide) (by decide) hij
      | exact (rP (by decide) (by decide) p.end_mem_support) hij
      | exact (rP (by decide) (by decide) p.end_mem_support) hij.symm
      | exact (rP (by decide) (by decide) (p.getVert_mem_support 1)) hij
      | exact (rP (by decide) (by decide) (p.getVert_mem_support 1)) hij.symm
  have p2 : p.getVert 2 = v := by rw [←hpl, p.getVert_length]
  refine ⟨⟨f,hfi⟩, ?_⟩
  change G.Adj (f 0) (f 1) ∧ G.Adj (f 2) (f 1) ∧ G.Adj (f 0) (f 3) ∧
    G.Adj (f 0) (f 4) ∧ G.Adj (f 5) (f 4) ∧ G.Adj (f 2) (f 6) ∧ G.Adj (f 2) (f 7)
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
  exact ⟨by simpa using p.adj_getVert_succ (i:=0) (by omega),
    by simpa [p2] using (p.adj_getVert_succ (i:=1) (by omega)).symm,
    hul, by simpa using r.adj_getVert_succ (i:=0) (by omega),
    by simpa using (r.adj_getVert_succ (i:=1) (by omega)).symm, hvb, hvc⟩

/-- If adjacent branch vertices are excluded, a distance-two pair with a reachable
third branch contains the extended double star. -/
theorem extendedDoubleStar_of_close_pair (hG : G.IsAcyclic)
    (hnadj : ∀ {u v}, Branch G u → Branch G v → ¬ G.Adj u v)
    {a b c : V} (ha : Branch G a) (hb : Branch G b) (hc : Branch G c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hreachAB : G.Reachable a b) (hreachCA : G.Reachable c a) (hd : G.dist a b = 2) :
    ExtendedDoubleStar G := by
  classical
  obtain ⟨p, hpdist⟩ := hreachAB.exists_walk_length_eq_dist
  have hp := p.isPath_of_length_eq_dist hpdist
  have hpl : p.length = 2 := hpdist.trans hd
  obtain ⟨ca, hca⟩ := hreachCA.exists_isPath
  obtain ⟨m, cm, hcm, hm, hfirst, _⟩ :=
    tree_first_hit ca {x | x ∈ p.support} p.start_mem_support hca
  change m ∈ p.support at hm
  have hsep (w : V) (hw : Branch G w) (hn : w ≠ c) (r : G.Walk w c) : 2 ≤ r.length := by
    by_contra! hlt
    have h0 : r.length ≠ 0 := fun he => hn ((Walk.length_eq_zero_iff.mp he).eq)
    exact hnadj hw hc (r.adj_of_length_eq_one (by omega))
  by_cases hma : m = a
  · subst m
    refine doubleStar_of_arms hG ha hb hab hp hcm.reverse hpl (hsep a ha hac _) ?_
    intro x hx hy
    exact hfirst x (by simpa using hy) hx
  by_cases hmb : m = b
  · subst m
    refine doubleStar_of_arms hG hb ha hab.symm hp.reverse hcm.reverse
      (by simpa using hpl) (hsep b hb hbc _) ?_
    intro x hx hy
    exact hfirst x (by simpa using hy) (by simpa using hx)
  have hm' : m = p.getVert 1 := by
    obtain ⟨i, he, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    have h2 : p.getVert 2 = b := by rw [←hpl, p.getVert_length]
    have hi2 : i ≤ 2 := hpl ▸ hi
    interval_cases i
    · exact (hma (by simpa using he.symm)).elim
    · exact he.symm
    · exact (hmb (by simpa [h2] using he.symm)).elim
  have hadjA : G.Adj a m := by
    simpa [hm'] using p.adj_getVert_succ (i:=0) (by omega)
  have hadjB : G.Adj m b := by
    have h2 : p.getVert 2 = b := by rw [←hpl, p.getVert_length]
    simpa [hm',h2] using p.adj_getVert_succ (i:=1) (by omega)
  by_cases hmc : m = c
  · exact (hnadj ha (hmc ▸ hc) hadjA).elim
  let z := cm.reverse.snd
  have hcz : G.Adj m z := cm.reverse.adj_snd (Walk.not_nil_of_ne hmc)
  have hzcm : z ∈ cm.support := by
    change cm.reverse.getVert 1 ∈ cm.support
    simpa only [Walk.support_reverse, List.mem_reverse] using cm.reverse.getVert_mem_support 1
  have hzp : z ∉ p.support := fun hz => hcz.ne' (hfirst z hzcm hz)
  have hbm : Branch G m := ⟨a,b,z,hadjA.symm,hadjB,hcz,hab,
    fun he => hzp (he ▸ p.start_mem_support), fun he => hzp (he ▸ p.end_mem_support)⟩
  exact (hnadj ha hbm hadjA).elim

/-- Two local obstructions ensure that any tree component has at most two branch vertices. -/
theorem no_three_branches (hG : G.IsAcyclic)
    (hnadj : ∀ {u v}, Branch G u → Branch G v → ¬ G.Adj u v)
    (hnstar : ¬ ExtendedDoubleStar G) (hntripod : ¬ Tripod124 G)
    {a b c : V} (ha : Branch G a) (hb : Branch G b) (hc : Branch G c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hreachAB : G.Reachable a b) (hreachCA : G.Reachable c a) : False := by
  classical
  have hsep {u v : V} (hu : Branch G u) (hv : Branch G v) (hne : u ≠ v)
      (hau : G.Reachable a u) (huv : G.Reachable u v) : 3 ≤ G.dist u v := by
    by_contra! hlt
    have hd0 : G.dist u v ≠ 0 := fun he => hne (huv.dist_eq_zero_iff.mp he)
    have hd1 : G.dist u v ≠ 1 := fun he => hnadj hu hv (G.dist_eq_one_iff_adj.mp he)
    have hd2 : G.dist u v = 2 := by omega
    have hbu := hreachAB.symm.trans hau
    have hcu := hreachCA.trans hau
    have h3 : ∃ w, Branch G w ∧ w ≠ u ∧ w ≠ v ∧ G.Reachable w u := by
      by_cases hau' : a = u
      · subst u
        by_cases hbv : b = v
        · subst v
          exact ⟨c,hc,hac.symm,hbc.symm,hcu⟩
        · exact ⟨b,hb,hab.symm,hbv,hbu⟩
      · by_cases hav : a = v
        · subst v
          by_cases hbu' : b = u
          · subst u
            exact ⟨c,hc,hbc.symm,hac.symm,hcu⟩
          · exact ⟨b,hb,hbu',hab.symm,hbu⟩
        · exact ⟨a,ha,hau',hav,hau⟩
    obtain ⟨w,hw,hwu,hwv,hr⟩ := h3
    exact hnstar (extendedDoubleStar_of_close_pair hG hnadj hu hv hw hne hwu.symm hwv.symm huv hr hd2)
  exact hntripod ((tripodArms124_of_three_branches_in_component hG hsep ha hb hc hab hac hbc
    hreachAB hreachCA).tripod124)

#print axioms extendedDoubleStar_of_close_pair
#print axioms no_three_branches
end GowersLongTree
