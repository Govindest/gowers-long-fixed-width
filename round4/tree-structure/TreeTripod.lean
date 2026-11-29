import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! A separated triple of branch vertices in a tree forces a (1,2,4)-tripod. -/

namespace GowersLongTree

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The local meaning of degree at least three, with no local finiteness assumption. -/
def Branch (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private def Apart {m a b : V} (p : G.Walk m a) (q : G.Walk m b) : Prop :=
  ∀ x ∈ p.support, x ∈ q.support → x = m

private theorem Apart.symm {m a b : V} {p : G.Walk m a} {q : G.Walk m b}
    (h : Apart p q) : Apart q p :=
  fun x hq hp => h x hp hq

theorem tree_first_hit {u v : V} (p : G.Walk u v) (S : Set V) (hv : v ∈ S)
    (hp : p.IsPath) :
    ∃ m, ∃ q : G.Walk u m, q.IsPath ∧ m ∈ S ∧
      (∀ x ∈ q.support, x ∈ S → x = m) ∧ q.support ⊆ p.support := by
  classical
  induction p with
  | nil =>
    exact ⟨_, .nil, Walk.IsPath.nil, hv, by simp, fun _ hx => hx⟩
  | @cons u w v h p ih =>
    by_cases hu : u ∈ S
    · refine ⟨u, .nil, Walk.IsPath.nil, hu, by simp, ?_⟩
      intro x hx
      have he : x = u := by simpa using hx
      subst x
      exact List.mem_cons_self
    · obtain ⟨m, q, hq, hm, hfirst, hsub⟩ := ih hv hp.of_cons
      refine ⟨m, .cons h q, hq.cons (fun huq => (Walk.cons_isPath_iff _ _).mp hp |>.2 (hsub huq)),
        hm, ?_, ?_⟩
      · intro x hx hS
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (hu hS).elim
        · exact hfirst x hx hS
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub hx)

private theorem median_arms {a b c : V} (hab : G.Reachable a b) (hca : G.Reachable c a) :
    ∃ m, ∃ (p : G.Walk m a) (q : G.Walk m b) (r : G.Walk m c),
      p.IsPath ∧ q.IsPath ∧ r.IsPath ∧ Apart p q ∧ Apart p r ∧ Apart q r := by
  classical
  obtain ⟨ab, hp⟩ := hab.exists_isPath
  obtain ⟨ca, hq⟩ := hca.exists_isPath
  obtain ⟨m, cm, hcm, hm, hfirst, _⟩ :=
    tree_first_hit ca {x | x ∈ ab.support} ab.start_mem_support hq
  change m ∈ ab.support at hm
  let am := ab.takeUntil m hm
  let mb := ab.dropUntil m hm
  have heq : am.append mb = ab := ab.take_spec hm
  have happ : (am.append mb).IsPath := heq ▸ hp
  refine ⟨m, am.reverse, mb, cm.reverse, happ.of_append_left.reverse, happ.of_append_right,
    hcm.reverse, ?_, ?_, ?_⟩
  · intro x hx hy
    have hx' : x ∈ am.support := by simpa using hx
    by_contra hn
    exact happ.ne_of_mem_support_of_append hn hx' hy rfl
  · intro x hx hy
    apply hfirst x (by simpa using hy)
    exact heq ▸ (am.mem_support_append_iff mb).mpr (Or.inl (by simpa using hx))
  · intro x hx hy
    exact hfirst x (by simpa using hy) (heq ▸ (am.mem_support_append_iff mb).mpr (Or.inr hx))

private theorem branch_of_arms {m a b c : V} {p : G.Walk m a} {q : G.Walk m b}
    {r : G.Walk m c} (hp : m ≠ a) (hq : m ≠ b) (hr : m ≠ c)
    (hpq : Apart p q) (hpr : Apart p r) (hqr : Apart q r) : Branch G m := by
  have hadjP := p.adj_snd (Walk.not_nil_of_ne hp)
  have hadjQ := q.adj_snd (Walk.not_nil_of_ne hq)
  have hadjR := r.adj_snd (Walk.not_nil_of_ne hr)
  have hp' : p.snd ∈ p.support := p.getVert_mem_support 1
  have hq' : q.snd ∈ q.support := q.getVert_mem_support 1
  have hr' : r.snd ∈ r.support := r.getVert_mem_support 1
  refine ⟨p.snd, q.snd, r.snd, hadjP, hadjQ, hadjR, ?_, ?_, ?_⟩
  · intro he
    exact hadjP.ne' (hpq _ hp' (he ▸ hq'))
  · intro he
    exact hadjP.ne' (hpr _ hp' (he ▸ hr'))
  · intro he
    exact hadjQ.ne' (hqr _ hq' (he ▸ hr'))

private theorem two_branch_arms {a b c : V}
    (ha : Branch G a) (hb : Branch G b) (hc : Branch G c)
    (hneAB : a ≠ b) (hneAC : a ≠ c) (hneBC : b ≠ c)
    (hab : G.Reachable a b) (hca : G.Reachable c a) :
    ∃ m u v, ∃ (p : G.Walk m u) (q : G.Walk m v),
      Branch G m ∧ Branch G u ∧ Branch G v ∧ m ≠ u ∧ m ≠ v ∧
      p.IsPath ∧ q.IsPath ∧ Apart p q ∧ G.Reachable a m := by
  obtain ⟨m, p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := median_arms hab hca
  by_cases hma : m = a
  · subst m
    exact ⟨a, b, c, q, r, ha, hb, hc, hneAB, hneAC, hq, hr, hqr, SimpleGraph.Reachable.rfl⟩
  by_cases hmb : m = b
  · subst m
    exact ⟨b, a, c, p, r, hb, ha, hc, hneAB.symm, hneBC, hp, hr, hpr, hab⟩
  by_cases hmc : m = c
  · subst m
    exact ⟨c, a, b, p, q, hc, ha, hb, hneAC.symm, hneBC.symm, hp, hq, hpq, hca.symm⟩
  exact ⟨m, a, b, p, q, branch_of_arms hma hmb hmc hpq hpr hqr, ha, hb, hma, hmb, hp, hq, hpq, p.reachable.symm⟩

private theorem Branch.exists_outside_two {m : V} (h : Branch G m) (x y : V) :
    ∃ a, G.Adj m a ∧ a ≠ x ∧ a ≠ y := by
  classical
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := h
  by_cases hax : a = x
  · subst x
    by_cases hby : b = y
    · subst y
      exact ⟨c, hc, hac.symm, hbc.symm⟩
    · exact ⟨b, hb, hab.symm, hby⟩
  · by_cases hay : a = y
    · subst y
      by_cases hbx : b = x
      · subst x
        exact ⟨c, hc, hbc.symm, hac.symm⟩
      · exact ⟨b, hb, hbx, hab.symm⟩
    · exact ⟨a, ha, hax, hay⟩

private theorem path_of_apart {m u v : V} {p : G.Walk m u} {q : G.Walk m v}
    (hp : p.IsPath) (hq : q.IsPath) (ha : Apart p q) : (p.reverse.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine hp.reverse.support_nodup.append hq.support_nodup.tail ?_
  rw [List.disjoint_iff_ne]
  intro x hx y hy hxy
  subst y
  have hmem : x ∈ q.support := List.mem_of_mem_tail hy
  have he : x = m := ha x (by simpa using hx) hmem
  subst x
  have huniq := hq.support_nodup
  rw [← q.cons_tail_support, List.nodup_cons] at huniq
  exact huniq.1 hy

/-- Three vertex-disjoint arms away from their common center, of lengths at least 1, 2, and 4. -/
def TripodArms124 (G : SimpleGraph V) : Prop :=
  ∃ m u v t, ∃ (p : G.Walk m u) (q : G.Walk m v),
    p.IsPath ∧ q.IsPath ∧ 2 ≤ p.length ∧ 4 ≤ q.length ∧
      (∀ x ∈ p.support, x ∈ q.support → x = m) ∧
      G.Adj m t ∧ t ∉ p.support ∧ t ∉ q.support

/-- The branch separation condition only concerns distinct branches. Other vertices may be
arbitrarily close. Connectivity is needed only for the component containing the three branches. -/
theorem tripodArms124_of_three_branches_in_component (hG : G.IsAcyclic) {a b c : V}
    (hsep : ∀ {u v}, Branch G u → Branch G v → u ≠ v →
      G.Reachable a u → G.Reachable u v → 3 ≤ G.dist u v)
    (ha : Branch G a) (hb : Branch G b) (hc : Branch G c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hreachAB : G.Reachable a b) (hreachCA : G.Reachable c a) :
    TripodArms124 G := by
  obtain ⟨m, u, v, p, q, hbm, hbu, hbv, hmu, hmv, hp, hq, hpq, hreachAM⟩ :=
    two_branch_arms ha hb hc hab hac hbc hreachAB hreachCA
  have hpLen := (hsep hbm hbu hmu hreachAM p.reachable).trans (G.dist_le p)
  have hqLen := (hsep hbm hbv hmv hreachAM q.reachable).trans (G.dist_le q)
  let path := p.reverse.append q
  have hpath : path.IsPath := path_of_apart hp hq hpq
  obtain ⟨v', hnew, havoid, _⟩ := hbv.exists_outside_two path.penultimate path.penultimate
  have hfresh : v' ∉ path.support := fun hv' =>
    havoid (hG.eq_penultimate_of_adj_end hpath hnew hv')
  have hnewP : v' ∉ p.support := fun hv' =>
    hfresh ((p.reverse.mem_support_append_iff q).mpr (Or.inl (by simpa using hv')))
  have hnewQ : v' ∉ q.support := fun hv' =>
    hfresh ((p.reverse.mem_support_append_iff q).mpr (Or.inr hv'))
  let q' := q.concat hnew
  have hq' : q'.IsPath := hq.concat hnewQ hnew
  have hq'Len : 4 ≤ q'.length := by simp [q']; omega
  have hpq' : Apart p q' := by
    intro x hx hy
    change x ∈ (q.concat hnew).support at hy
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hpq x hx hy
    · exact (hnewP hx).elim
  obtain ⟨t, hmt, htp, htq⟩ := hbm.exists_outside_two p.snd q'.snd
  exact ⟨m, u, v', t, p, q', hp, hq', by omega, hq'Len, hpq', hmt,
    fun ht' => htp (hG.eq_snd_of_adj_start hp hmt ht'),
    fun ht' => htq (hG.eq_snd_of_adj_start hq' hmt ht')⟩

/-- Order of the vertices: center, short tip, the two vertices of the second arm, then
the four vertices of the longest arm. The bipartition by depth is
(row indices 0,3,5,7) and (column indices 1,2,4,6), up to exchange. -/
def Tripod124 (G : SimpleGraph V) : Prop :=
  ∃ f : Fin 8 ↪ V, G.Adj (f 0) (f 1) ∧ G.Adj (f 0) (f 2) ∧ G.Adj (f 2) (f 3) ∧
    G.Adj (f 0) (f 4) ∧ G.Adj (f 4) (f 5) ∧ G.Adj (f 5) (f 6) ∧ G.Adj (f 6) (f 7)

theorem TripodArms124.tripod124 (h : TripodArms124 G) : Tripod124 G := by
  classical
  obtain ⟨m,u,v,t,p,q,hp,hq,hpLen,hqLen,hapart,hmt,htp,htq⟩ := h
  let f : Fin 8 → V := ![m,t,p.getVert 1,p.getVert 2,q.getVert 1,q.getVert 2,q.getVert 3,q.getVert 4]
  have pn {i : ℕ} (hi : i ≤ 2) (hi0 : 0 < i) : p.getVert i ≠ m :=
    fun h => (Nat.ne_of_gt hi0) ((hp.getVert_eq_start_iff (hi.trans hpLen)).mp h)
  have qn {i : ℕ} (hi : i ≤ 4) (hi0 : 0 < i) : q.getVert i ≠ m :=
    fun h => (Nat.ne_of_gt hi0) ((hq.getVert_eq_start_iff (hi.trans hqLen)).mp h)
  have pp {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hne : i ≠ j) : p.getVert i ≠ p.getVert j :=
    fun h => hne (hp.getVert_injOn (hi.trans hpLen) (hj.trans hpLen) h)
  have qq {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (hne : i ≠ j) : q.getVert i ≠ q.getVert j :=
    fun h => hne (hq.getVert_injOn (hi.trans hqLen) (hj.trans hqLen) h)
  have pq {i j : ℕ} (hi : i ≤ 2) (hipos : 0 < i) : p.getVert i ≠ q.getVert j :=
    fun h => pn hi hipos (hapart _ (p.getVert_mem_support _) (h ▸ q.getVert_mem_support _))
  have pt {i : ℕ} : p.getVert i ≠ t := fun h => htp (h ▸ p.getVert_mem_support _)
  have qt {i : ℕ} : q.getVert i ≠ t := fun h => htq (h ▸ q.getVert_mem_support _)
  have hfi : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp [f] at hij
      exfalso
      first
      | exact hmt.ne hij
      | exact hmt.ne' hij
      | exact pt hij
      | exact pt hij.symm
      | exact qt hij
      | exact qt hij.symm
      | exact pn (by decide) (by decide) hij
      | exact pn (by decide) (by decide) hij.symm
      | exact qn (by decide) (by decide) hij
      | exact qn (by decide) (by decide) hij.symm
      | exact pp (by decide) (by decide) (by decide) hij
      | exact qq (by decide) (by decide) (by decide) hij
      | exact pq (by decide) (by decide) hij
      | exact pq (by decide) (by decide) hij.symm
  refine ⟨⟨f,hfi⟩, ?_⟩
  change G.Adj (f 0) (f 1) ∧ G.Adj (f 0) (f 2) ∧ G.Adj (f 2) (f 3) ∧
    G.Adj (f 0) (f 4) ∧ G.Adj (f 4) (f 5) ∧ G.Adj (f 5) (f 6) ∧ G.Adj (f 6) (f 7)
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val]
  exact ⟨hmt,
    by simpa using p.adj_getVert_succ (i:=0) (by omega),
    by simpa using p.adj_getVert_succ (i:=1) (by omega),
    by simpa using q.adj_getVert_succ (i:=0) (by omega),
    by simpa using q.adj_getVert_succ (i:=1) (by omega),
    by simpa using q.adj_getVert_succ (i:=2) (by omega),
    by simpa using q.adj_getVert_succ (i:=3) (by omega)⟩

theorem tripod124_of_three_branches (hG : G.IsAcyclic)
    (hsep : ∀ {u v}, Branch G u → Branch G v → u ≠ v → G.Reachable u v → 3 ≤ G.dist u v)
    {a b c : V} (ha : Branch G a) (hb : Branch G b) (hc : Branch G c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hreachAB : G.Reachable a b) (hreachCA : G.Reachable c a) :
    Tripod124 G :=
  (tripodArms124_of_three_branches_in_component hG (fun hu hv hne _ hr => hsep hu hv hne hr)
    ha hb hc hab hac hbc hreachAB hreachCA).tripod124

#print axioms tripodArms124_of_three_branches_in_component
#print axioms tripod124_of_three_branches
end GowersLongTree
