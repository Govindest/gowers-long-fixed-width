module

public import WidthThree

@[expose] public section

/-! An additive upper bound for width-four 2-increasing rectangles. -/

namespace GowersLongWidthFour
open Arxiv.«1609.08688» Finset

section Fibers

variable {ι : Type*} [DecidableEq ι]

def fiber (a : Finset ι) (f : ι → ℕ) (i : ι) : Finset ι :=
  a.filter (fun j => f j = f i)

omit [DecidableEq ι] in
lemma mem_fiber (a : Finset ι) (f : ι → ℕ) (i j : ι) :
    j ∈ fiber a f i ↔ j ∈ a ∧ f j = f i := mem_filter

omit [DecidableEq ι] in
lemma fiber_eq (a : Finset ι) (f : ι → ℕ) {i j : ι} (h : f i = f j) :
    fiber a f i = fiber a f j := by simp [fiber, h]

omit [DecidableEq ι] in
lemma own_fiber {a : Finset ι} {i : ι} (f : ι → ℕ) (hi : i ∈ a) :
    i ∈ fiber a f i := (mem_fiber a f i i).2 ⟨hi,rfl⟩

omit [DecidableEq ι] in
private lemma fiber_pos {a : Finset ι} {i : ι} (f : ι → ℕ) (hi : i ∈ a) :
    0 < (fiber a f i).card := card_pos.2 ⟨i, own_fiber f hi⟩

lemma fiber_other {a : Finset ι} {i : ι} (f : ι → ℕ) (hi : i ∈ a)
    (h : 2 ≤ (fiber a f i).card) : ∃ j ∈ a, j ≠ i ∧ f j = f i := by
  have hp : 0 < ((fiber a f i).erase i).card := by
    rw [card_erase_of_mem (own_fiber f hi)]
    omega
  obtain ⟨j,hj⟩ := card_pos.1 hp
  obtain ⟨hne,hj⟩ := mem_erase.1 hj
  exact ⟨j,((mem_fiber a f i j).1 hj).1,hne,((mem_fiber a f i j).1 hj).2⟩

def Align (p q r s : ℕ) := (p < q ∧ r < s) ∨ (q < p ∧ s < r)

private lemma Align.swapped {p q r s : ℕ} (h : Align p q r s) : Align r s p q := by
  unfold Align at *
  omega

structure Conditions (a : Finset ι) (x y z : ι → ℕ) : Prop where
  xBounds : ∀ i ∈ a, x i ∈ Icc 1 4
  yTie : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → y i = y j → Align (x i) (x j) (z i) (z j)
  zTie : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → z i = z j → Align (x i) (x j) (y i) (y j)
  xTie : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → x i = x j → Align (y i) (y j) (z i) (z j)

variable {a b : Finset ι} {x y z : ι → ℕ}

omit [DecidableEq ι] in
lemma Conditions.restrict (h : Conditions a x y z) (hab : b ⊆ a) :
    Conditions b x y z where
  xBounds i hi := h.xBounds i (hab hi)
  yTie i hi j hj := h.yTie i (hab hi) j (hab hj)
  zTie i hi j hj := h.zTie i (hab hi) j (hab hj)
  xTie i hi j hj := h.xTie i (hab hi) j (hab hj)

omit [DecidableEq ι] in
lemma Conditions.swap (h : Conditions a x y z) : Conditions a x z y where
  xBounds := h.xBounds
  yTie := h.zTie
  zTie := h.yTie
  xTie i hi j hj hij heq := (h.xTie i hi j hj hij heq).swapped

lemma diff_slices (h : Conditions a x y z) {i j k : ι}
    (hi : i ∈ a) (hj : j ∈ a) (hk : k ∈ a) (hij : i ≠ j) (hkj : k ≠ j)
    (hy : y i = y j) (hz : z k = z j) : x i ≠ x k := by
  intro hx
  have ha := h.yTie i hi j hj hij hy
  have hb := h.zTie k hk j hj hkj hz
  by_cases he : i = k
  · subst k
    unfold Align at ha hb
    omega
  · have hc := h.xTie i hi k hk he hx
    unfold Align at ha hb hc
    omega

private lemma x_inj_two_fibers (h : Conditions a x y z) {i : ι} (hi : i ∈ a) :
    Set.InjOn x (↑(fiber a y i ∪ fiber a z i) : Set ι) := by
  intro j hj k hk hx
  by_contra hne
  change j ∈ fiber a y i ∪ fiber a z i at hj
  change k ∈ fiber a y i ∪ fiber a z i at hk
  rcases mem_union.1 hj with hj | hj <;> rcases mem_union.1 hk with hk | hk
  · obtain ⟨hj, hyj⟩ := (mem_fiber a y i j).1 hj
    obtain ⟨hk, hyk⟩ := (mem_fiber a y i k).1 hk
    have := h.yTie j hj k hk hne (hyj.trans hyk.symm)
    unfold Align at this
    omega
  · obtain ⟨hj, hyj⟩ := (mem_fiber a y i j).1 hj
    obtain ⟨hk, hzk⟩ := (mem_fiber a z i k).1 hk
    by_cases hj' : j = i
    · subst j
      have := h.zTie i hi k hk hne hzk.symm
      unfold Align at this
      omega
    by_cases hk' : k = i
    · subst k
      have := h.yTie j hj i hi hne hyj
      unfold Align at this
      omega
    exact diff_slices h hj hi hk hj' hk' hyj hzk hx
  · obtain ⟨hj, hzj⟩ := (mem_fiber a z i j).1 hj
    obtain ⟨hk, hyk⟩ := (mem_fiber a y i k).1 hk
    by_cases hj' : j = i
    · subst j
      have := h.yTie i hi k hk hne hyk.symm
      unfold Align at this
      omega
    by_cases hk' : k = i
    · subst k
      have := h.zTie j hj i hi hne hzj
      unfold Align at this
      omega
    exact diff_slices h hk hi hj hk' hj' hyk hzj hx.symm
  · obtain ⟨hj, hzj⟩ := (mem_fiber a z i j).1 hj
    obtain ⟨hk, hzk⟩ := (mem_fiber a z i k).1 hk
    have := h.zTie j hj k hk hne (hzj.trans hzk.symm)
    unfold Align at this
    omega

private lemma fiber_inter (h : Conditions a x y z) {i : ι} (hi : i ∈ a) :
    fiber a y i ∩ fiber a z i = {i} := by
  ext j
  simp only [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hj,hk⟩
    obtain ⟨hj,hyj⟩ := (mem_fiber a y i j).1 hj
    obtain ⟨-,hzj⟩ := (mem_fiber a z i j).1 hk
    by_contra hne
    have := h.yTie j hj i hi hne hyj
    unfold Align at this
    omega
  · rintro rfl
    exact ⟨own_fiber y hi, own_fiber z hi⟩

theorem fiber_degree_sum (h : Conditions a x y z) {i : ι} (hi : i ∈ a) :
    (fiber a y i).card + (fiber a z i).card ≤ 5 := by
  have hcard := card_image_of_injOn (x_inj_two_fibers h hi)
  have hle : ((fiber a y i ∪ fiber a z i).image x).card ≤ (Icc 1 4 : Finset ℕ).card := by
    apply card_le_card
    intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hd
    rcases mem_union.1 hj with hj | hj
    · exact h.xBounds j ((mem_fiber a y i j).1 hj).1
    · exact h.xBounds j ((mem_fiber a z i j).1 hj).1
  have hm := card_union_add_card_inter (fiber a y i) (fiber a z i)
  rw [fiber_inter h hi, card_singleton] at hm
  rw [show (Icc 1 4 : Finset ℕ).card = 4 by decide] at hle
  omega

/-- If each occupied rank has at least two incident points, all row fibers
have degree exactly two. It applies to every finite subset of the points. -/
theorem row_degree_two_of_no_leaves (h : Conditions a x y z)
    (hy₂ : ∀ i ∈ a, 2 ≤ (fiber a y i).card)
    (hz₂ : ∀ i ∈ a, 2 ≤ (fiber a z i).card)
    {p : ι} (hp : p ∈ a) : (fiber a y p).card = 2 := by
  have hsum := fiber_degree_sum h hp
  have hy := hy₂ p hp
  have hz := hz₂ p hp
  by_contra hne
  have hrow : (fiber a y p).card = 3 := by omega
  let D := (fiber a y p).image x
  have hD : D.card = 3 := (card_image_of_injOn (fun _ hj _ hk he =>
    x_inj_two_fibers h hp (mem_union_left _ hj) (mem_union_left _ hk) he)).trans hrow
  have hsub : D ⊆ Icc 1 4 := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hd
    exact h.xBounds j ((mem_fiber a y p j).1 hj).1
  have hdcard : ((Icc 1 4 : Finset ℕ) \ D).card = 1 := by
    rw [card_sdiff_of_subset hsub, hD]
    decide
  obtain ⟨d,hd⟩ := card_eq_one.1 hdcard
  have hdI : d ∈ (Icc 1 4 : Finset ℕ) := (mem_sdiff.1 (show d ∈ Icc 1 4 \ D by simp [hd])).1
  have hdM : d ∉ D := (mem_sdiff.1 (show d ∈ Icc 1 4 \ D by simp [hd])).2
  have hDmem (c : ℕ) (hc : c ∈ (Icc 1 4 : Finset ℕ)) (hne : c ≠ d) : c ∈ D := by
    by_contra hnc
    have := show c ∈ Icc 1 4 \ D from mem_sdiff.2 ⟨hc,hnc⟩
    simp [hd,hne] at this
  have hmate (i : ι) (hi : i ∈ fiber a y p) :
      ∃ j ∈ a, z j = z i ∧ j ≠ i ∧ x j = d := by
    obtain ⟨hiA,hiY⟩ := (mem_fiber a y p i).1 hi
    obtain ⟨j,hjA,hji,hjZ⟩ := fiber_other z hiA (hz₂ i hiA)
    have hjD : x j ∉ D := by
      intro hm
      obtain ⟨k,hk,hkx⟩ := mem_image.1 hm
      obtain ⟨hkA,hkY⟩ := (mem_fiber a y p k).1 hk
      by_cases hki : k = i
      · subst k
        have hh := h.zTie j hjA i hiA hji hjZ
        unfold Align at hh
        omega
      · exact diff_slices h hkA hiA hjA hki hji (hkY.trans hiY.symm) hjZ hkx
    refine ⟨j,hjA,hjZ,hji,?_⟩
    have hm := mem_sdiff.2 ⟨h.xBounds j hjA,hjD⟩
    simpa [hd] using hm
  have hleast : ∃ i ∈ fiber a y p, ∀ k ∈ fiber a y p, x i ≤ x k := by
    obtain ⟨i,hi,he⟩ := mem_image.1 (min'_mem D (card_pos.1 (by omega : 0 < D.card)))
    exact ⟨i, hi, fun k hk => he.le.trans (min'_le D _ (mem_image_of_mem x hk))⟩
  have hgreatest : ∃ i ∈ fiber a y p, ∀ k ∈ fiber a y p, x k ≤ x i := by
    obtain ⟨i,hi,he⟩ := mem_image.1 (max'_mem D (card_pos.1 (by omega : 0 < D.card)))
    exact ⟨i, hi, fun k hk => (le_max' D _ (mem_image_of_mem x hk)).trans he.ge⟩
  obtain ⟨l,hl,hmin⟩ := hleast
  obtain ⟨u,hu,hmax⟩ := hgreatest
  obtain ⟨hlA,hlY⟩ := (mem_fiber a y p l).1 hl
  obtain ⟨huA,huY⟩ := (mem_fiber a y p u).1 hu
  obtain ⟨l',hl'A,hl'Z,hl'l,hl'X⟩ := hmate l hl
  obtain ⟨u',hu'A,hu'Z,hu'u,hu'X⟩ := hmate u hu
  have hlxne : x l ≠ d := fun he => hdM (he ▸ mem_image_of_mem x hl)
  have huxne : x u ≠ d := fun he => hdM (he ▸ mem_image_of_mem x hu)
  have hlI := mem_Icc.1 (h.xBounds l hlA)
  have huI := mem_Icc.1 (h.xBounds u huA)
  have hlow := h.zTie l' hl'A l hlA hl'l hl'Z
  have hhigh := h.zTie u' hu'A u huA hu'u hu'Z
  have hdE : d = 1 ∨ d = 4 := by
    have hdb := mem_Icc.1 hdI
    by_contra hdN
    have h1 : 1 ≠ d := by omega
    have h4 : 4 ≠ d := by omega
    obtain ⟨i,hi,hix⟩ := mem_image.1 (hDmem 1 (by decide) h1)
    obtain ⟨j,hj,hjx⟩ := mem_image.1 (hDmem 4 (by decide) h4)
    have hlxm := hmin i hi
    have huxm := hmax j hj
    have hlu : l ≠ u := by intro he; subst u; omega
    have halign := h.yTie l hlA u huA hlu (hlY.trans huY.symm)
    have hZlt : z l < z u := by unfold Align at halign; omega
    have hlu' : l' ≠ u' := by intro he; subst u'; omega
    have hcross := h.xTie l' hl'A u' hu'A hlu' (hl'X.trans hu'X.symm)
    unfold Align at hlow hhigh hcross
    omega
  rcases hdE with hdE | hdE
  · obtain ⟨k,hk,hkne,hkY⟩ := fiber_other y hu'A (hy₂ u' hu'A)
    have hkS := h.yTie k hk u' hu'A hkne hkY
    have hkI := mem_Icc.1 (h.xBounds k hk)
    have hkD := hDmem (x k) (h.xBounds k hk) (by unfold Align at hkS; omega)
    obtain ⟨i,hi,hix⟩ := mem_image.1 hkD
    obtain ⟨hiA,hiY⟩ := (mem_fiber a y p i).1 hi
    have hiZ : z i ≤ z u := by
      by_cases he : i = u
      · subst i; rfl
      · have ha := h.yTie i hiA u huA he (hiY.trans huY.symm)
        have hh := hmax i hi
        unfold Align at ha
        omega
    have hik : i ≠ k := by
      intro he
      subst i
      unfold Align at hhigh hkS
      omega
    have hh := h.xTie i hiA k hk hik hix
    unfold Align at hhigh hkS hh
    omega
  · obtain ⟨k,hk,hkne,hkY⟩ := fiber_other y hl'A (hy₂ l' hl'A)
    have hkS := h.yTie k hk l' hl'A hkne hkY
    have hkI := mem_Icc.1 (h.xBounds k hk)
    have hkD := hDmem (x k) (h.xBounds k hk) (by unfold Align at hkS; omega)
    obtain ⟨i,hi,hix⟩ := mem_image.1 hkD
    obtain ⟨hiA,hiY⟩ := (mem_fiber a y p i).1 hi
    have hiZ : z l ≤ z i := by
      by_cases he : i = l
      · subst i; rfl
      · have ha := h.yTie i hiA l hlA he (hiY.trans hlY.symm)
        have hh := hmin i hi
        unfold Align at ha
        omega
    have hik : i ≠ k := by
      intro he
      subst i
      unfold Align at hlow hkS
      omega
    have hh := h.xTie i hiA k hk hik hix
    unfold Align at hlow hkS hh
    omega

#print axioms row_degree_two_of_no_leaves

/-- Every occupied row and column has two points. -/
def TwoRegular (a : Finset ι) (y z : ι → ℕ) : Prop :=
  (∀ i ∈ a, (fiber a y i).card = 2) ∧ (∀ i ∈ a, (fiber a z i).card = 2)

omit [DecidableEq ι] in
lemma card_twice_image (a : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ a, (fiber a f i).card = 2) : a.card = 2 * (a.image f).card := by
  rw [card_eq_sum_card_image f a]
  have he (d : ℕ) (hd : d ∈ a.image f) : (a.filter (fun i => f i = d)).card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hd
    exact h i hi
  rw [sum_congr rfl he]
  simp [mul_comm]

lemma image_erase_of_mem {p : ι} (hp : p ∈ a) (f : ι → ℕ) :
    a.image f = insert (f p) ((a.erase p).image f) := by
  rw [← image_insert, insert_erase hp]

lemma rank_absent_of_degree_one {p : ι} (hp : p ∈ a) (f : ι → ℕ)
    (h : (fiber a f p).card = 1) : f p ∉ (a.erase p).image f := by
  intro hmem
  obtain ⟨i,hi,hf⟩ := mem_image.1 hmem
  obtain ⟨hip,hia⟩ := mem_erase.1 hi
  have hle : (fiber a f p).card ≤ 1 := h.le
  exact hip (card_le_one.1 hle i ((mem_fiber a f p i).2 ⟨hia,hf⟩) p (own_fiber f hp))

lemma rank_erase_loss {p : ι} (hp : p ∈ a) (f : ι → ℕ) :
    (a.image f).card = ((a.erase p).image f).card +
      if f p ∈ (a.erase p).image f then 0 else 1 := by
  rw [image_erase_of_mem hp f]
  split
  · rename_i h
    rw [insert_eq_of_mem h, add_zero]
  · rename_i h
    rw [card_insert_of_notMem h]

/-- The incidence pseudoforest edge bound, proved by deleting singleton ranks. -/
theorem support_ge_card (h : Conditions a x y z) :
    a.card ≤ (a.image y).card + (a.image z).card := by
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    by_cases hy : ∀ i ∈ a, 2 ≤ (fiber a y i).card
    · by_cases hz : ∀ i ∈ a, 2 ≤ (fiber a z i).card
      · have hy' := card_twice_image a y (fun i hi => row_degree_two_of_no_leaves h hy hz hi)
        have hz' := card_twice_image a z (fun i hi => row_degree_two_of_no_leaves h.swap hz hy hi)
        omega
      · push Not at hz
        obtain ⟨p,hp,hz⟩ := hz
        have hn := fiber_pos z hp
        have han : (fiber a z p).card = 1 := by omega
        have hr := ih (a.erase p) (erase_ssubset hp) (h.restrict (erase_subset p a))
        have hyC := rank_erase_loss hp y
        rw [rank_erase_loss hp z, if_neg (rank_absent_of_degree_one hp z han)]
        rw [← card_erase_add_one hp]
        split at hyC <;> omega
    · push Not at hy
      obtain ⟨p,hp,hy⟩ := hy
      have hn := fiber_pos y hp
      have han : (fiber a y p).card = 1 := by omega
      have hr := ih (a.erase p) (erase_ssubset hp) (h.restrict (erase_subset p a))
      have hzC := rank_erase_loss hp z
      rw [rank_erase_loss hp y, if_neg (rank_absent_of_degree_one hp y han)]
      rw [← card_erase_add_one hp]
      split at hzC <;> omega

/-- No larger subset can add a point incident to an occupied rank of a two-regular
subset. The geometric proof of this fact is separate from leaf deletion. -/
def CoresIsolated (a : Finset ι) (y z : ι → ℕ) : Prop :=
  ∀ b ⊆ a, TwoRegular b y z → ∀ p ∈ a, p ∉ b →
    y p ∉ b.image y ∧ z p ∉ b.image z

/-- Removing leaf edges at equality cannot discard an entire component. If a
core is isolated, reversing the final removal contradicts equality. -/
theorem twoRegular_of_tight (h : Conditions a x y z) (hisolate : CoresIsolated a y z)
    (heq : a.card = (a.image y).card + (a.image z).card) :
    TwoRegular a y z := by
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    have hleaf {p : ι} (hp : p ∈ a)
        (hleaf : (fiber a y p).card = 1 ∨ (fiber a z p).card = 1) : False := by
      let b := a.erase p
      have hba : b ⊆ a := erase_subset p a
      have hb := h.restrict hba
      have hsmall := support_ge_card hb
      have hcard : b.card + 1 = a.card := card_erase_add_one hp
      have hyC := rank_erase_loss hp y
      have hzC := rank_erase_loss hp z
      have hlocal : b.card = (b.image y).card + (b.image z).card := by
        change (a.image y).card = (b.image y).card + if y p ∈ b.image y then 0 else 1 at hyC
        change (a.image z).card = (b.image z).card + if z p ∈ b.image z then 0 else 1 at hzC
        rcases hleaf with hy | hz
        · rw [if_neg (rank_absent_of_degree_one hp y hy)] at hyC
          split at hzC <;> omega
        · rw [if_neg (rank_absent_of_degree_one hp z hz)] at hzC
          split at hyC <;> omega
      have hbi : CoresIsolated b y z := fun c hcb hc i hi hin =>
        hisolate c (hcb.trans hba) hc i (hba hi) hin
      have hreg := ih b (erase_ssubset hp) hb hbi hlocal
      have ⟨hnY,hnZ⟩ := hisolate b hba hreg p hp (notMem_erase p a)
      rw [if_neg hnY] at hyC
      rw [if_neg hnZ] at hzC
      dsimp [b] at hlocal hcard hyC hzC
      omega
    have hy (i : ι) (hi : i ∈ a) : 2 ≤ (fiber a y i).card := by
      have hn := fiber_pos y hi
      by_contra hlt
      exact hleaf hi (Or.inl (by omega))
    have hz (i : ι) (hi : i ∈ a) : 2 ≤ (fiber a z i).card := by
      have hn := fiber_pos z hi
      by_contra hlt
      exact hleaf hi (Or.inr (by omega))
    exact ⟨fun i hi => row_degree_two_of_no_leaves h hy hz hi,
      fun i hi => row_degree_two_of_no_leaves h.swap hz hy hi⟩

lemma tight_square_upper (h : Conditions a x y z) (hY : (a.image y).card ≤ n)
    (hZ : (a.image z).card ≤ n)
    (hisolate : CoresIsolated a y z)
    (hparity : TwoRegular a y z → Even (a.image y).card) :
    a.card ≤ 2*n - n % 2 := by
  have hs := support_ge_card h
  by_cases hn : n % 2 = 0
  · omega
  · by_contra hbad
    have hty : (a.image y).card = n := by omega
    have htz : (a.image z).card = n := by omega
    have heq : a.card = (a.image y).card + (a.image z).card := by omega
    obtain ⟨k,hk⟩ := hparity (twoRegular_of_tight h hisolate heq)
    rw [hty] at hk
    omega

#print axioms support_ge_card
#print axioms twoRegular_of_tight
#print axioms tight_square_upper

/-- The strict majority relation on triples written as three coordinate maps. -/
def Majority (x y z : ι → ℕ) (p q : ι) : Prop :=
  (x p < x q ∧ y p < y q) ∨ (x p < x q ∧ z p < z q) ∨ (y p < y q ∧ z p < z q)

def NoMajorityTriangle (a : Finset ι) (x y z : ι → ℕ) : Prop :=
  ∀ i ∈ a, ∀ j ∈ a, ∀ k ∈ a, Majority x y z i j → Majority x y z j k → ¬ Majority x y z k i

omit [DecidableEq ι] in
lemma NoMajorityTriangle.swap (h : NoMajorityTriangle a x y z) :
    NoMajorityTriangle a x z y := by
  intro i hi j hj k hk hij hjk hki
  apply h i hi j hj k hk
  all_goals unfold Majority at *; omega

def Mixed (p q : ℕ) : Prop := (p ≤ 2 ∧ 2 < q) ∨ (2 < p ∧ q ≤ 2)

def SameColor (p q : ℕ) : Prop := (p ≤ 2 ∧ q ≤ 2) ∨ (2 < p ∧ 2 < q)

/-- Every row has an opposite-group partner, and every column has a same-group partner. -/
structure OrientedCore (b : Finset ι) (x y z : ι → ℕ) : Prop where
  row : ∀ i ∈ b, ∃ j ∈ b, j ≠ i ∧ y j = y i ∧ Mixed (x i) (x j)
  col : ∀ i ∈ b, ∃ j ∈ b, j ≠ i ∧ z j = z i ∧ SameColor (x i) (x j)

omit [DecidableEq ι] in
theorem oriented_core_row_isolated (h : Conditions a x y z) (hba : b ⊆ a)
    (hc : OrientedCore b x y z) {i : ι} (hi : i ∈ a) (hib : i ∉ b) :
    y i ∉ b.image y := by
  classical
  intro hy
  obtain ⟨j,hj,hjy⟩ := mem_image.1 hy
  have hjp : ∃ p ∈ b, y p = y i ∧ SameColor (x i) (x p) := by
    by_cases hsame : SameColor (x i) (x j)
    · exact ⟨j,hj,hjy,hsame⟩
    · obtain ⟨p,hp,_,hpy,hg⟩ := hc.row j hj
      refine ⟨p,hp,hpy.trans hjy,?_⟩
      unfold SameColor Mixed at *
      omega
  obtain ⟨p,hp,hpy,hpg⟩ := hjp
  obtain ⟨q,hq,hqp,hqz,hqg⟩ := hc.col p hp
  have hip : i ≠ p := fun he => hib (he ▸ hp)
  have hg₁ := h.yTie i hi p (hba hp) hip hpy.symm
  have hg₂ := h.zTie q (hba hq) p (hba hp) hqp hqz
  have hci := mem_Icc.1 (h.xBounds i hi)
  have hcp := mem_Icc.1 (h.xBounds p (hba hp))
  have hcq := mem_Icc.1 (h.xBounds q (hba hq))
  have hxiq : x i = x q := by
    unfold Align SameColor at *
    omega
  exact diff_slices h hi (hba hp) (hba hq) hip hqp hpy.symm hqz hxiq

omit [DecidableEq ι] in
set_option maxHeartbeats 2000000 in
theorem oriented_core_col_isolated (h : Conditions a x y z) (hba : b ⊆ a)
    (ht : NoMajorityTriangle a x y z) (hc : OrientedCore b x y z)
    {i : ι} (hi : i ∈ a) (hib : i ∉ b) : z i ∉ b.image z := by
  intro hz
  obtain ⟨p,hp,hpz⟩ := mem_image.1 hz
  obtain ⟨q,hq,hqp,hqz,hqg⟩ := hc.col p hp
  have hip : i ≠ p := fun he => hib (he ▸ hp)
  have hiq : i ≠ q := fun he => hib (he ▸ hq)
  have hilp := h.zTie i hi p (hba hp) hip hpz.symm
  have hilq := h.zTie i hi q (hba hq) hiq (hqz.trans hpz).symm
  have hilpq := h.zTie p (hba hp) q (hba hq) hqp.symm hqz.symm
  obtain ⟨r,hr,hrp,hry,hrg⟩ := hc.row p hp
  have hrlp := h.yTie r (hba hr) p (hba hp) hrp hry
  have hir : i ≠ r := fun he => hib (he ▸ hr)
  obtain ⟨s,hs,hsr,hsz,hsg⟩ := hc.col r hr
  have hsrl := h.zTie s (hba hs) r (hba hr) hsr hsz
  have his : i ≠ s := fun he => hib (he ▸ hs)
  have hiX := mem_Icc.1 (h.xBounds i hi)
  have hpX := mem_Icc.1 (h.xBounds p (hba hp))
  have hqX := mem_Icc.1 (h.xBounds q (hba hq))
  have hrX := mem_Icc.1 (h.xBounds r (hba hr))
  have hsX := mem_Icc.1 (h.xBounds s (hba hs))
  simp only [Align, SameColor, Mixed] at hilp hilq hilpq hrlp hsrl hqg hrg hsg
  have hxi : (x i ≤ 2 ∧ 2 < x p) ∨ (2 < x i ∧ x p ≤ 2) := by omega
  have hxis : x i = x s ∨ x i = x r := by omega
  have hxiR : x i ≠ x r := by
    intro hx
    have hrI := h.xTie i hi r (hba hr) hir hx
    unfold Align at hrI
    omega
  have hxis' := hxis.resolve_right hxiR
  have hsi := h.xTie i hi s (hba hs) his hxis'
  unfold Align at hsi
  obtain ⟨t,htb,hts,hty,htg⟩ := hc.row s hs
  have htX := mem_Icc.1 (h.xBounds t (hba htb))
  have htsl := h.yTie t (hba htb) s (hba hs) hts hty
  simp only [Align, Mixed] at htg htsl
  have htX' : x t = x p ∨ x t = x q := by omega
  have hpT : y t ≠ y p := by omega
  have hqT : y t ≠ y q := by omega
  have htZ : Align (y t) (y p) (z t) (z i) ∨ Align (y t) (y q) (z t) (z i) := by
    rcases htX' with htX' | htX'
    · exact Or.inl (hpz ▸ h.xTie t (hba htb) p (hba hp) (fun he => hpT (he ▸ rfl)) htX')
    · exact Or.inr ((hqz.trans hpz) ▸ h.xTie t (hba htb) q (hba hq) (fun he => hqT (he ▸ rfl)) htX')
  unfold Align at htZ
  rcases hxi with hxi | hxi
  · apply ht i hi r (hba hr) t (hba htb)
    all_goals unfold Majority; omega
  · apply ht r (hba hr) i hi t (hba htb)
    all_goals unfold Majority; omega

/-- An oriented two-regular core has even total row support. -/
theorem oriented_core_row_even (hreg : TwoRegular b y z)
    (hc : OrientedCore b x y z) : Even (b.image y).card := by
  let low := b.filter (fun i => x i ≤ 2)
  have hlowY : b.image y = low.image y := by
    apply le_antisymm _ (image_subset_image (filter_subset _ _))
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hd
    by_cases hl : x i ≤ 2
    · exact mem_image_of_mem _ (mem_filter.2 ⟨hi,hl⟩)
    · obtain ⟨j,hj,_,hjy,hjg⟩ := hc.row i hi
      have hlowJ : x j ≤ 2 := by unfold Mixed at hjg; omega
      exact mem_image.2 ⟨j,mem_filter.2 ⟨hj,hlowJ⟩,hjy⟩
  have hYinj : Set.InjOn y (↑low : Set ι) := by
    intro p hp q hq hy
    by_contra hne
    obtain ⟨hp,hpl⟩ := mem_filter.1 (show p ∈ low from hp)
    obtain ⟨hq,hql⟩ := mem_filter.1 (show q ∈ low from hq)
    obtain ⟨i,hi,hip,hiy,hg⟩ := hc.row p hp
    have hiX : 2 < x i := by unfold Mixed at hg; omega
    have hiq : i ≠ q := fun he => (by subst q; omega)
    have hthree : ({p,q,i} : Finset ι) ⊆ fiber b y p := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact own_fiber y hp
      · exact (mem_fiber b y p _).2 ⟨hq,hy.symm⟩
      · exact (mem_fiber b y p _).2 ⟨hi,hiy⟩
    have hcard := card_le_card hthree
    simp [hne, hip.symm, hiq.symm] at hcard
    have htwo := hreg.1 p hp
    omega
  have hcol : ∀ i ∈ low, (fiber low z i).card = 2 := by
    intro i hi
    obtain ⟨hi,hx⟩ := mem_filter.1 hi
    obtain ⟨j,hj,hji,hjz,hjg⟩ := hc.col i hi
    have hjl : x j ≤ 2 := by unfold SameColor at hjg; omega
    have hsub₁ : ({i,j} : Finset ι) ⊆ fiber low z i := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with he | he
      · rw [he]
        exact own_fiber z (mem_filter.2 ⟨hi,hx⟩)
      · rw [he]
        exact (mem_fiber low z i j).2 ⟨mem_filter.2 ⟨hj,hjl⟩,hjz⟩
    have hsub₂ : fiber low z i ⊆ fiber b z i := by
      intro p hp
      obtain ⟨hp,hpz⟩ := (mem_fiber low z i p).1 hp
      exact (mem_fiber b z i p).2 ⟨(mem_filter.1 hp).1,hpz⟩
    have hle₁ := card_le_card hsub₁
    have hle₂ := card_le_card hsub₂
    simp [hji.symm] at hle₁
    have ht := hreg.2 i hi
    omega
  have hcard := card_twice_image low z hcol
  rw [hlowY, card_image_of_injOn hYinj]
  exact ⟨(low.image z).card, by omega⟩

#print axioms oriented_core_row_isolated
#print axioms oriented_core_col_isolated
#print axioms oriented_core_row_even

/-- At every core point one neighbor is in its group and one is in the other group. -/
def CycleMix (b : Finset ι) (x y z : ι → ℕ) : Prop :=
  ∀ i ∈ b, ∃ j ∈ b, ∃ k ∈ b, j ≠ i ∧ k ≠ i ∧ y j = y i ∧ z k = z i ∧
    ((Mixed (x i) (x j) ∧ SameColor (x i) (x k)) ∨
      (SameColor (x i) (x j) ∧ Mixed (x i) (x k)))

lemma mate_unique {i j k : ι} {b : Finset ι} (f : ι → ℕ)
    (hi : i ∈ b) (hj : j ∈ b) (hk : k ∈ b) (hji : j ≠ i) (hki : k ≠ i)
    (hjb : f j = f i) (hkb : f k = f i) (h : (fiber b f i).card = 2) : j = k := by
  by_contra hjk
  have hsub : ({i,j,k} : Finset ι) ⊆ fiber b f i := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with he | he | he <;> rw [he]
    · exact own_fiber f hi
    · exact (mem_fiber b f i j).2 ⟨hj,hjb⟩
    · exact (mem_fiber b f i k).2 ⟨hk,hkb⟩
  have := card_le_card hsub
  simp [hji.symm,hki.symm,hjk,h] at this

def HasMixedMate (b : Finset ι) (x f : ι → ℕ) (i : ι) : Prop :=
  ∃ j ∈ b, j ≠ i ∧ f j = f i ∧ Mixed (x i) (x j)

omit [DecidableEq ι] in
private lemma Mixed.symm {p q : ℕ} (h : Mixed p q) : Mixed q p := by
  unfold Mixed at *
  omega

omit [DecidableEq ι] in
private lemma mixed_false_of_same {p q : ℕ} (hs : SameColor p q) : ¬ Mixed p q := by
  unfold Mixed SameColor at *
  omega

private lemma hasMixedMate_iff_neighbor (f : ι → ℕ) {i j : ι}
    (hi : i ∈ b) (hj : j ∈ b) (hne : j ≠ i) (heq : f j = f i)
    (hf : ∀ i ∈ b, (fiber b f i).card = 2) :
    HasMixedMate b x f i ↔ Mixed (x i) (x j) := by
  constructor
  · rintro ⟨k,hk,hki,hfk,hx⟩
    have he := mate_unique f hi hj hk hne hki heq hfk (hf i hi)
    rwa [he]
  · intro hx
    exact ⟨j,hj,hne,heq,hx⟩

private lemma hasMixedMate_stable (f : ι → ℕ) {i j : ι}
    (hi : i ∈ b) (hj : j ∈ b) (hne : j ≠ i) (heq : f j = f i)
    (hf : ∀ i ∈ b, (fiber b f i).card = 2) :
    HasMixedMate b x f i ↔ HasMixedMate b x f j := by
  rw [hasMixedMate_iff_neighbor f hi hj hne heq hf,
    hasMixedMate_iff_neighbor f hj hi hne.symm heq.symm hf]
  exact ⟨Mixed.symm, Mixed.symm⟩

private lemma mixed_row_iff_not_col (hreg : TwoRegular b y z) (hmix : CycleMix b x y z)
    {i : ι} (hi : i ∈ b) : HasMixedMate b x y i ↔ ¬ HasMixedMate b x z i := by
  obtain ⟨j,hj,k,hk,hji,hki,hy,hz,hm⟩ := hmix i hi
  rw [hasMixedMate_iff_neighbor y hi hj hji hy hreg.1,
    hasMixedMate_iff_neighbor z hi hk hki hz hreg.2]
  simp only [Mixed, SameColor] at *
  omega

private lemma fiber_two_of_mate {b₁ b₂ : Finset ι} (hsub : b₁ ⊆ b₂) (f : ι → ℕ)
    (hf : ∀ i ∈ b₂, (fiber b₂ f i).card = 2)
    (hm : ∀ i ∈ b₁, ∃ j ∈ b₁, j ≠ i ∧ f j = f i) :
    ∀ i ∈ b₁, (fiber b₁ f i).card = 2 := by
  intro i hi
  have hle : fiber b₁ f i ⊆ fiber b₂ f i := by
    intro k hk
    obtain ⟨ha,hb⟩ := (mem_fiber b₁ f i k).1 hk
    exact (mem_fiber b₂ f i k).2 ⟨hsub ha,hb⟩
  obtain ⟨j,hj,hji,hjy⟩ := hm i hi
  have hge : ({i,j} : Finset ι) ⊆ fiber b₁ f i := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with he | he <;> rw [he]
    · exact own_fiber f hi
    · exact (mem_fiber b₁ f i j).2 ⟨hj,hjy⟩
  have h₁ := card_le_card hle
  have h₂ := card_le_card hge
  simp [hji.symm] at h₂
  have h₃ := hf i (hsub hi)
  omega

/-- Split a core into two orientations without a choice of cycles. -/
theorem oriented_partition (hreg : TwoRegular b y z) (hmix : CycleMix b x y z) :
    ∃ L R : Finset ι, Disjoint L R ∧ L ∪ R = b ∧
      TwoRegular L y z ∧ TwoRegular R y z ∧
      OrientedCore L x y z ∧ OrientedCore R x z y := by
  classical
  let L := b.filter (HasMixedMate b x y)
  let R := b.filter (fun i => ¬ HasMixedMate b x y i)
  have hL : L ⊆ b := filter_subset _ _
  have hR : R ⊆ b := filter_subset _ _
  have hdis : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_filter.1 hj).2 (mem_filter.1 hi).2
  have hun : L ∪ R = b := by
    ext i
    simp only [L,R,mem_union,mem_filter]
    tauto
  have hLor : OrientedCore L x y z := by
    constructor
    · intro i hi
      obtain ⟨hbi,hy⟩ := mem_filter.1 hi
      obtain ⟨j,hj,hji,hjy,hcol⟩ := hy
      exact ⟨j,mem_filter.2 ⟨hj,⟨i,hbi,hji.symm,hjy.symm,hcol.symm⟩⟩,hji,hjy,hcol⟩
    · intro i hi
      obtain ⟨hbi,hy⟩ := mem_filter.1 hi
      have hnz := (mixed_row_iff_not_col hreg hmix hbi).1 hy
      obtain ⟨j,hj,k,hk,_,hki,_,hky,hcol⟩ := hmix i hbi
      have hsame : SameColor (x i) (x k) := by
        rcases hcol with h₁ | h₂
        · exact h₁.2
        · exact (hnz ⟨k,hk,hki,hky,h₂.2⟩).elim
      have hnk := mt (hasMixedMate_stable z hbi hk hki hky hreg.2).2 hnz
      have hLk := (mixed_row_iff_not_col hreg hmix hk).2 hnk
      exact ⟨k,mem_filter.2 ⟨hk,hLk⟩,hki,hky,hsame⟩
  have hRor : OrientedCore R x z y := by
    constructor
    · intro i hi
      obtain ⟨hbi,hny⟩ := mem_filter.1 hi
      have hz : HasMixedMate b x z i := by
        by_contra hnz
        exact hny ((mixed_row_iff_not_col hreg hmix hbi).2 hnz)
      obtain ⟨j,hj,hji,hjz,hcol⟩ := hz
      have hZJ : HasMixedMate b x z j := ⟨i,hbi,hji.symm,hjz.symm,hcol.symm⟩
      have hNYJ := mt (mixed_row_iff_not_col hreg hmix hj).1 (not_not_intro hZJ)
      exact ⟨j,mem_filter.2 ⟨hj,hNYJ⟩,hji,hjz,hcol⟩
    · intro i hi
      obtain ⟨hbi,hny⟩ := mem_filter.1 hi
      obtain ⟨j,hj,k,hk,hji,_,hjy,_,hcol⟩ := hmix i hbi
      have hsame : SameColor (x i) (x j) := by
        rcases hcol with h₁ | h₂
        · exact (hny ⟨j,hj,hji,hjy,h₁.1⟩).elim
        · exact h₂.1
      have hnj := mt (hasMixedMate_stable y hbi hj hji hjy hreg.1).2 hny
      exact ⟨j,mem_filter.2 ⟨hj,hnj⟩,hji,hjy,hsame⟩
  have hregL : TwoRegular L y z :=
    ⟨fiber_two_of_mate hL y hreg.1 (by intro i hi; exact (hLor.row i hi).imp fun j _ => by aesop),
     fiber_two_of_mate hL z hreg.2 (by intro i hi; exact (hLor.col i hi).imp fun j _ => by aesop)⟩
  have hregR : TwoRegular R y z :=
    ⟨fiber_two_of_mate hR y hreg.1 (by intro i hi; exact (hRor.col i hi).imp fun j _ => by aesop),
     fiber_two_of_mate hR z hreg.2 (by intro i hi; exact (hRor.row i hi).imp fun j _ => by aesop)⟩
  exact ⟨L,R,hdis,hun,hregL,hregR,hLor,hRor⟩

theorem isolate_of_cycleMix (h : Conditions a x y z) (ht : NoMajorityTriangle a x y z)
    (hgeom : ∀ b ⊆ a, TwoRegular b y z → CycleMix b x y z) : CoresIsolated a y z := by
  intro b hba hr i hi hni
  obtain ⟨L,R,_,hun,_,_,horL,horR⟩ := oriented_partition hr (hgeom b hba hr)
  have hL : L ⊆ b := hun ▸ subset_union_left
  have hR : R ⊆ b := hun ▸ subset_union_right
  have hniL : i ∉ L := fun ha => hni (hL ha)
  have hniR : i ∉ R := fun ha => hni (hR ha)
  have hyL := oriented_core_row_isolated h (hL.trans hba) horL hi hniL
  have hzL := oriented_core_col_isolated h (hL.trans hba) ht horL hi hniL
  have hzR := oriented_core_row_isolated h.swap (hR.trans hba) horR hi hniR
  have hyR := oriented_core_col_isolated h.swap (hR.trans hba) ht.swap horR hi hniR
  rw [← hun, image_union, image_union, mem_union, mem_union]
  exact ⟨not_or_intro hyL hyR, not_or_intro hzL hzR⟩

theorem even_of_cycleMix (h : Conditions b x y z)
    (hr : TwoRegular b y z) (hmix : CycleMix b x y z) : Even (b.image y).card := by
  obtain ⟨L,R,hd,hun,hrL,hrR,horL,horR⟩ := oriented_partition hr hmix
  have hL : L ⊆ b := hun ▸ subset_union_left
  have hR : R ⊆ b := hun ▸ subset_union_right
  have hl := oriented_core_row_even hrL horL
  have hrz := oriented_core_row_even ⟨hrR.2,hrR.1⟩ horR
  have hry := card_twice_image R y hrR.1
  have hrz' := card_twice_image R z hrR.2
  have hyEq : (R.image y).card = (R.image z).card := by omega
  have hnd : Disjoint (L.image y) (R.image y) := by
    rw [disjoint_left]
    intro d hdL hdR
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hdR
    have hni : i ∉ L := fun him => (disjoint_left.1 hd him hi)
    exact oriented_core_row_isolated h hL horL (hR hi) hni hdL
  rw [← hun, image_union, card_union_of_disjoint hnd, hyEq]
  exact hl.add hrz

theorem square_upper_of_cycleMix (h : Conditions a x y z) (ht : NoMajorityTriangle a x y z)
    (hy : (a.image y).card ≤ n) (hz : (a.image z).card ≤ n)
    (hgeom : ∀ b ⊆ a, TwoRegular b y z → CycleMix b x y z) :
    a.card ≤ 2*n - n % 2 :=
  tight_square_upper h hy hz (isolate_of_cycleMix h ht hgeom)
    (fun hr => even_of_cycleMix h hr (hgeom a (Subset.rfl) hr))

#print axioms square_upper_of_cycleMix

/-- Neither direction has an exceptional point in the core. -/
def NoExceptional (b : Finset ι) (x y z : ι → ℕ) : Prop :=
  ∀ i ∈ b, ∀ j ∈ b, ∀ k ∈ b, j ≠ i → k ≠ i → y j = y i → z k = z i →
    Mixed (x i) (x j) → ¬ Mixed (x i) (x k)

theorem cycleMix_of_noExceptional (h : Conditions b x y z) (hreg : TwoRegular b y z)
    (he : NoExceptional b x y z) : CycleMix b x y z := by
  intro i hi
  obtain ⟨j,hj,hji,hjy⟩ := fiber_other y hi (hreg.1 i hi).ge
  obtain ⟨k,hk,hki,hkz⟩ := fiber_other z hi (hreg.2 i hi).ge
  refine ⟨j,hj,k,hk,hji,hki,hjy,hkz,?_⟩
  by_cases hjm : Mixed (x i) (x j)
  · have hnot := he i hi j hj k hk hji hki hjy hkz hjm
    exact Or.inl ⟨hjm, by unfold SameColor Mixed at *; omega⟩
  · have hji' := h.yTie j hj i hi hji hjy
    have hki' := h.zTie k hk i hi hki hkz
    have hd := diff_slices h hj hi hk hji hki hjy hkz
    have hib := mem_Icc.1 (h.xBounds i hi)
    have hjb := mem_Icc.1 (h.xBounds j hj)
    have hkb := mem_Icc.1 (h.xBounds k hk)
    apply Or.inr
    simp only [Mixed, SameColor, Align] at *
    omega

end Fibers

section Lists

open GowersLongWidthThree

abbrev Coord (s : List (Fin 3 → ℕ)) (d : Fin 3) (i : Fin s.length) := s.get i d
variable {s : List (Fin 3 → ℕ)}

private theorem orders_of_tie (hs : IsIncreasing₂ s) {i j : Fin s.length}
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hne : i ≠ j) (heq : Coord s a i = Coord s a j) :
    Align (Coord s b i) (Coord s b j) (Coord s c i) (Coord s c j) := by
  have needed {u v : Fin s.length} (h : lt₂ (s.get u) (s.get v)) {d e : Fin 3}
      (hne : d ≠ e) (heq : Coord s d u = Coord s d v) : Coord s e u < Coord s e v :=
    lt_of_not_ge (fun hle => not_lt₂_of_exists d e hne heq.ge hle h)
  rcases lt_or_gt_of_ne hne with h | h
  · have hs' := List.pairwise_iff_get.1 hs i j h
    exact Or.inl ⟨needed hs' hab heq,needed hs' hac heq⟩
  · have hs' := List.pairwise_iff_get.1 hs j i h
    exact Or.inr ⟨needed hs' hab heq.symm,needed hs' hac heq.symm⟩

lemma majority_iff_lt₂ (s : List (Fin 3 → ℕ)) (i j : Fin s.length) :
    Majority (Coord s 0) (Coord s 1) (Coord s 2) i j ↔ lt₂ (s.get i) (s.get j) := by
  constructor
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact ⟨0,1,by decide,ha,hb⟩
    · exact ⟨0,2,by decide,ha,hb⟩
    · exact ⟨1,2,by decide,ha,hb⟩
  · rintro ⟨a,b,hab,ha,hb⟩
    fin_cases a <;> fin_cases b <;>
      first
      | exact (hab rfl).elim
      | exact Or.inl ⟨ha,hb⟩
      | exact Or.inl ⟨hb,ha⟩
      | exact Or.inr (Or.inl ⟨ha,hb⟩)
      | exact Or.inr (Or.inl ⟨hb,ha⟩)
      | exact Or.inr (Or.inr ⟨ha,hb⟩)
      | exact Or.inr (Or.inr ⟨hb,ha⟩)

theorem no_triangle_of_list (hs : IsIncreasing₂ s) (b : Finset (Fin s.length)) :
    NoMajorityTriangle b (Coord s 0) (Coord s 1) (Coord s 2) := by
  have hk {i j : Fin s.length} (hi : Majority (Coord s 0) (Coord s 1) (Coord s 2) i j) :
      i < j := by
    by_contra hn
    rcases le_iff_lt_or_eq.mp (le_of_not_gt hn) with hgt | heq
    · have hbad := (majority_iff_lt₂ s j i).2 (List.pairwise_iff_get.1 hs j i hgt)
      unfold Majority at hbad hi
      omega
    · rw [heq] at hi
      unfold Majority at hi
      omega
  intro i _ j _ k _ hij hjk hki
  exact (not_lt_of_gt ((hk hij).trans (hk hjk))) (hk hki)

theorem conditions_of_list {m n : ℕ} (hs : IsIncreasing₂ s) (hr : InRectangle 4 m n s)
    (b : Finset (Fin s.length)) :
    Conditions b (Coord s 0) (Coord s 1) (Coord s 2) where
  xBounds i _ := Finset.mem_Icc.2 (hr _ (List.get_mem _ _)).1
  yTie i _ j _ hij hy := orders_of_tie hs (by decide) (by decide) hij hy
  zTie i _ j _ hij hz := orders_of_tie hs (by decide) (by decide) hij hz
  xTie i _ j _ hij hx := orders_of_tie hs (by decide) (by decide) hij hx

private theorem y_support_bound {m n : ℕ} (hr : InRectangle 4 m n s)
    (b : Finset (Fin s.length)) : (b.image (Coord s 1)).card ≤ m := by
  calc
    _ ≤ (Finset.Icc 1 m).card := by
      apply card_le_card
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact Finset.mem_Icc.2 (hr _ (List.get_mem _ _)).2.1
    _ = _ := by simp [Nat.card_Icc]

private theorem z_support_bound {m n : ℕ} (hr : InRectangle 4 m n s)
    (b : Finset (Fin s.length)) : (b.image (Coord s 2)).card ≤ n := by
  calc
    _ ≤ (Finset.Icc 1 n).card := by
      apply card_le_card
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact Finset.mem_Icc.2 (hr _ (List.get_mem _ _)).2.2
    _ = _ := by simp [Nat.card_Icc]

theorem additive_upper_list {m n : ℕ} (hs : IsIncreasing₂ s) (hr : InRectangle 4 m n s) :
    s.length ≤ m+n := by
  let b : Finset (Fin s.length) := univ
  have hb := support_ge_card (conditions_of_list hs hr b)
  have h := y_support_bound hr b
  have h' := z_support_bound hr b
  have hc : b.card = s.length := by simp [b]
  omega

theorem widthFour_upper_list_of_cycleMix {n : ℕ} (hs : IsIncreasing₂ s) (hr : InRectangle 4 n n s)
    (hgeom : ∀ b : Finset (Fin s.length), TwoRegular b (Coord s 1) (Coord s 2) →
      CycleMix b (Coord s 0) (Coord s 1) (Coord s 2)) :
    s.length ≤ 2*n - n % 2 := by
  let b : Finset (Fin s.length) := univ
  have hh := square_upper_of_cycleMix (conditions_of_list hs hr b) (no_triangle_of_list hs b)
    (y_support_bound hr b) (z_support_bound hr b) (fun a _ ha => hgeom a ha)
  simpa [b] using hh

theorem widthFour_upper_list_of_noExceptional {n : ℕ} (hs : IsIncreasing₂ s) (hr : InRectangle 4 n n s)
    (hgeom : ∀ b : Finset (Fin s.length), TwoRegular b (Coord s 1) (Coord s 2) →
      NoExceptional b (Coord s 0) (Coord s 1) (Coord s 2)) :
    s.length ≤ 2*n - n % 2 :=
  widthFour_upper_list_of_cycleMix hs hr (fun b hb =>
    cycleMix_of_noExceptional (conditions_of_list hs hr b) hb (hgeom b hb))

#print axioms additive_upper_list
#print axioms widthFour_upper_list_of_cycleMix

end Lists
end GowersLongWidthFour
