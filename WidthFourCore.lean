module

public import WidthFourDescent

@[expose] public section

namespace GowersLongWidthFourDescent

def Low (p : Point) : Prop := p.x ≤ 2
def Same (p q : Point) : Prop := Low p ↔ Low q

structure Core where
  s : Set Point
  row : Point → Point
  col : Point → Point
  width : ∀ p ∈ s, 1 ≤ p.x ∧ p.x ≤ 4
  cmp : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Ahead p q ∨ Ahead q p
  tri : ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, Ahead p q → Ahead q r → ¬ Ahead r p
  row_mem : ∀ p ∈ s, row p ∈ s
  col_mem : ∀ p ∈ s, col p ∈ s
  row_ne : ∀ p ∈ s, row p ≠ p
  col_ne : ∀ p ∈ s, col p ≠ p
  row_y : ∀ p ∈ s, (row p).y = p.y
  col_z : ∀ p ∈ s, (col p).z = p.z
  row_invol : ∀ p ∈ s, row (row p) = p
  col_invol : ∀ p ∈ s, col (col p) = p
  row_only : ∀ p ∈ s, ∀ q ∈ s, q.y = p.y → q = p ∨ q = row p
  col_only : ∀ p ∈ s, ∀ q ∈ s, q.z = p.z → q = p ∨ q = col p

namespace Core

variable (D : Core)

def Exceptional (p : Point) : Prop := ¬ Same p (D.row p) ∧ ¬ Same p (D.col p)
def Marked (p q : Point) : Prop := Same p q ∨ (D.Exceptional p ∧ D.Exceptional q)

private theorem cmpX {p q : Point} (hp : p ∈ D.s) (hq : q ∈ D.s)
    (hx : p.x = q.x) (hy : p.y < q.y) : p.z < q.z := by
  have hn : p ≠ q := by rintro rfl; omega
  rcases D.cmp p hp q hq hn with h | h <;> unfold Ahead at h <;> omega

private theorem cmpY {p q : Point} (hp : p ∈ D.s) (hq : q ∈ D.s)
    (hy : p.y = q.y) (hx : p.x < q.x) : p.z < q.z := by
  have hn : p ≠ q := by rintro rfl; omega
  rcases D.cmp p hp q hq hn with h | h <;> unfold Ahead at h <;> omega

private theorem cmpZ {p q : Point} (hp : p ∈ D.s) (hq : q ∈ D.s)
    (hz : p.z = q.z) (hx : p.x < q.x) : p.y < q.y := by
  have hn : p ≠ q := by rintro rfl; omega
  rcases D.cmp p hp q hq hn with h | h <;> unfold Ahead at h <;> omega

private theorem row_x_ne {p : Point} (hp : p ∈ D.s) : (D.row p).x ≠ p.x := by
  have hy := D.row_y p hp
  rcases D.cmp _ (D.row_mem p hp) _ hp (D.row_ne p hp) with h | h <;> unfold Ahead at h <;> omega

private theorem col_x_ne {p : Point} (hp : p ∈ D.s) : (D.col p).x ≠ p.x := by
  have hz := D.col_z p hp
  rcases D.cmp _ (D.col_mem p hp) _ hp (D.col_ne p hp) with h | h <;> unfold Ahead at h <;> omega

private theorem mates_x_ne {p : Point} (hp : p ∈ D.s) : (D.row p).x ≠ (D.col p).x := by
  intro he
  let q := D.row p
  let v := D.col p
  have hq : q ∈ D.s := D.row_mem p hp
  have hv : v ∈ D.s := D.col_mem p hp
  have qy : q.y = p.y := D.row_y p hp
  have vz : v.z = p.z := D.col_z p hp
  have qne := D.row_x_ne hp
  change q.x ≠ p.x at qne
  change q.x = v.x at he
  rcases lt_or_gt_of_ne qne with h | h
  · have qz : q.z < p.z := D.cmpY hq hp qy h
    have vy : v.y < p.y := D.cmpZ hv hp vz (by omega)
    have bad := D.cmpX hv hq he.symm (by omega)
    omega
  · have qz : p.z < q.z := D.cmpY hp hq qy.symm h
    have vy : p.y < v.y := D.cmpZ hp hv vz.symm (by omega)
    have bad := D.cmpX hq hv he (by omega)
    omega

def flip (p : Point) : Point := ⟨p.x,p.z,p.y⟩
@[simp] private theorem flip_flip (p : Point) : flip (flip p) = p := by cases p; rfl
@[simp] theorem ahead_flip (p q : Point) : Ahead (flip p) (flip q) ↔ Ahead p q := by
  unfold Ahead flip
  tauto

def swap : Core where
  s := flip ⁻¹' D.s
  row := fun p => flip (D.col (flip p))
  col := fun p => flip (D.row (flip p))
  width p hp := D.width (flip p) hp
  cmp p hp q hq ne := by
    have h : flip p ≠ flip q := fun hh => ne (by simpa using congrArg flip hh)
    simpa using D.cmp _ hp _ hq h
  tri p hp q hq r hr h₁ h₂ h₃ :=
    D.tri _ hp _ hq _ hr ((ahead_flip ..).2 h₁) ((ahead_flip ..).2 h₂) ((ahead_flip ..).2 h₃)
  row_mem p hp := by simpa using D.col_mem _ hp
  col_mem p hp := by simpa using D.row_mem _ hp
  row_ne p hp h := D.col_ne _ hp (by simpa using congrArg flip h)
  col_ne p hp h := D.row_ne _ hp (by simpa using congrArg flip h)
  row_y p hp := D.col_z _ hp
  col_z p hp := D.row_y _ hp
  row_invol p hp := by simpa using congrArg flip (D.col_invol _ hp)
  col_invol p hp := by simpa using congrArg flip (D.row_invol _ hp)
  row_only p hp q hq hy := by
    rcases D.col_only _ hp _ hq hy with h | h
    · left; simpa using congrArg flip h
    · right; simpa using congrArg flip h
  col_only p hp q hq hz := by
    rcases D.row_only _ hp _ hq hz with h | h
    · left; simpa using congrArg flip h
    · right; simpa using congrArg flip h

@[simp] private theorem swap_s_flip (p : Point) : flip p ∈ D.swap.s ↔ p ∈ D.s := by
  change flip (flip p) ∈ D.s ↔ p ∈ D.s
  simp
@[simp] private theorem swap_row_flip (p : Point) : D.swap.row (flip p) = flip (D.col p) := by
  simp [swap]
@[simp] private theorem swap_col_flip (p : Point) : D.swap.col (flip p) = flip (D.row p) := by
  simp [swap]
@[simp] private theorem low_flip (p : Point) : Low (flip p) ↔ Low p := Iff.rfl
@[simp] private theorem same_flip (p q : Point) : Same (flip p) (flip q) ↔ Same p q := by
  simp [Same]
@[simp] private theorem exceptional_swap (p : Point) : D.swap.Exceptional (flip p) ↔ D.Exceptional p := by
  simp [Exceptional, and_comm]

private theorem low_oriented {p : Point} (hp : p ∈ D.s) (lp : p.x ≤ 2)
    (xR : (D.row p).x = 3) (xC : (D.col p).x = 4) :
    p.x = 1 ∧ D.Exceptional (D.col p) ∧ ¬D.Exceptional (D.row p) := by
  let q := D.row p
  let v := D.col p
  let t := D.row v
  let s := D.col q
  have hp1 := (D.width p hp).1
  have hq := D.row_mem p hp
  have hv := D.col_mem p hp
  have ht := D.row_mem v hv
  have hs := D.col_mem q hq
  have qY : q.y = p.y := D.row_y p hp
  have vZ : v.z = p.z := D.col_z p hp
  have tY : t.y = v.y := D.row_y v hv
  have sZ : s.z = q.z := D.col_z q hq
  have qX : q.x = 3 := xR
  have vX : v.x = 4 := xC
  have qZ : p.z < q.z := D.cmpY hp hq qY.symm (by omega)
  have vY : p.y < v.y := D.cmpZ hp hv vZ.symm (by omega)
  have ht_ne : t.x ≠ v.x := D.row_x_ne hv
  have hvc : D.col v = p := D.col_invol p hp
  have ht_nep : t.x ≠ p.x := by
    have hh := D.mates_x_ne hv
    rw [hvc] at hh
    exact hh
  have ht_upper := (D.width t ht).2
  have ht_lower := (D.width t ht).1
  have tZ : t.z < p.z := by
    have h : t.z < v.z := D.cmpY ht hv tY (by omega)
    omega
  have tl : t.x ≤ 2 := by
    by_contra hn
    have h : q.z < t.z := D.cmpX hq ht (by omega : q.x = t.x) (by omega : q.y < t.y)
    omega
  have hs_bound := D.width s hs
  have hs_ne := D.col_x_ne hq
  change s.x ≠ q.x at hs_ne
  have hqR : D.row q = p := D.row_invol p hp
  have hs_nep : s.x ≠ p.x := by
    have h := D.mates_x_ne hq
    rw [hqR] at h
    exact h.symm
  have sX : s.x = 4 := by
    by_contra hn
    have sy : s.y < q.y := D.cmpZ hs hq sZ (by omega)
    have zz : s.z < t.z := D.cmpX hs ht (by omega : s.x = t.x) (by omega : s.y < t.y)
    omega
  have px : p.x = 1 := by
    by_contra hn
    have ht1 : t.x = 1 := by omega
    let u := D.col t
    have hu := D.col_mem t ht
    have uZ : u.z = t.z := D.col_z t ht
    have u_bounds := D.width u hu
    have hu_ne : u.x ≠ t.x := D.col_x_ne ht
    have u_ne4 : u.x ≠ v.x := by
      have h := D.mates_x_ne ht
      have htr : D.row t = v := D.row_invol _ hv
      rw [htr] at h
      exact h.symm
    have uy : t.y < u.y := D.cmpZ ht hu uZ.symm (by omega)
    rcases eq_or_ne u.x 3 with h3 | h3
    · have h : q.z < u.z := D.cmpX hq hu (qX.trans h3.symm) (by omega : q.y < u.y)
      omega
    · have h : p.z < u.z := D.cmpX hp hu (by omega : p.x = u.x) (by omega : p.y < u.y)
      omega
  refine ⟨px, ?_, ?_⟩
  · unfold Exceptional Same Low
    rw [hvc]
    change ¬ (v.x ≤ 2 ↔ t.x ≤ 2) ∧ ¬ (v.x ≤ 2 ↔ p.x ≤ 2)
    omega
  · unfold Exceptional Same Low
    change ¬ (¬ (q.x ≤ 2 ↔ (D.row q).x ≤ 2) ∧ ¬ (q.x ≤ 2 ↔ s.x ≤ 2))
    omega

private theorem low_exceptional {p : Point} (hp : p ∈ D.s) (lp : Low p)
    (ex : D.Exceptional p) :
    p.x = 1 ∧ ((D.row p).x = 4 ∧ D.Exceptional (D.row p) ∧ ¬ D.Exceptional (D.col p) ∨
    (D.col p).x = 4 ∧ D.Exceptional (D.col p) ∧ ¬ D.Exceptional (D.row p)) := by
  have ex' : ¬ (D.row p).x ≤ 2 ∧ ¬ (D.col p).x ≤ 2 := by
    change p.x ≤ 2 at lp
    change ¬ (p.x ≤ 2 ↔ (D.row p).x ≤ 2) ∧ ¬ (p.x ≤ 2 ↔ (D.col p).x ≤ 2) at ex
    omega
  have hr := (D.width _ (D.row_mem p hp)).2
  have hc := (D.width _ (D.col_mem p hp)).2
  have hne := D.mates_x_ne hp
  rcases eq_or_ne (D.row p).x 3 with he | he
  · have hf : (D.col p).x = 4 := by omega
    obtain ⟨px,v,q⟩ := D.low_oriented hp lp he hf
    exact ⟨px, Or.inr ⟨hf,v,q⟩⟩
  · have hr4 : (D.row p).x = 4 := by omega
    have hc3 : (D.col p).x = 3 := by omega
    obtain ⟨px,v,q⟩ :=
      D.swap.low_oriented ((D.swap_s_flip p).2 hp) (show (flip p).x ≤ 2 from lp)
        (by rw [swap_row_flip]; exact hc3) (by rw [swap_col_flip]; exact hr4)
    exact ⟨px, Or.inl ⟨hr4, by simpa using v, by simpa using q⟩⟩

private theorem high_oriented {p : Point} (hp : p ∈ D.s) (hx : 3 ≤ p.x)
    (xR : (D.row p).x = 2) (xC : (D.col p).x = 1) :
    p.x = 4 ∧ D.Exceptional (D.col p) ∧ ¬ D.Exceptional (D.row p) := by
  let q := D.row p
  let v := D.col p
  let t := D.row v
  have hq := D.row_mem p hp
  have hv := D.col_mem p hp
  have ht := D.row_mem v hv
  have qY : q.y = p.y := D.row_y p hp
  have vZ : v.z = p.z := D.col_z p hp
  have qX : q.x = 2 := xR
  have vX : v.x = 1 := xC
  have tY : t.y = v.y := D.row_y v hv
  have hvc : D.col v = p := D.col_invol p hp
  have tne : t.x ≠ v.x := D.row_x_ne hv
  have tnep : t.x ≠ p.x := by
    have h := D.mates_x_ne hv
    rw [hvc] at h
    exact h
  have vy : v.y < p.y := D.cmpZ hv hp vZ (by omega)
  have qz : q.z < p.z := D.cmpY hq hp qY (by omega)
  have th : 3 ≤ t.x := by
    by_contra hn
    have ht1 := (D.width t ht).1
    have htx : t.x = 2 := by omega
    have tz : v.z < t.z := D.cmpY hv ht tY.symm (by omega)
    have bad : t.z < q.z := D.cmpX ht hq (htx.trans qX.symm) (by omega : t.y < q.y)
    omega
  have exV : D.Exceptional v := by
    unfold Exceptional Same Low
    rw [hvc]
    change ¬ (v.x ≤ 2 ↔ t.x ≤ 2) ∧ ¬ (v.x ≤ 2 ↔ p.x ≤ 2)
    omega
  obtain ⟨_, hh⟩ := D.low_exceptional hv (by change v.x ≤ 2; omega) exV
  rcases hh with h | h
  · exfalso
    let w := D.col t
    have hw := D.col_mem t ht
    have wz : w.z = t.z := D.col_z t ht
    have ht4 : t.x = 4 := h.1
    have ht_ex : D.Exceptional t := h.2.1
    have wl : w.x ≤ 2 := by
      have hh := ht_ex.2
      change ¬(t.x ≤ 2 ↔ w.x ≤ 2) at hh
      omega
    have wne : w.x ≠ v.x := by
      have hh := D.mates_x_ne ht
      rw [show D.row t = v from D.row_invol _ hv] at hh
      exact hh.symm
    have wb := D.width w hw
    have wx : w.x = 2 := by omega
    have wy : w.y < t.y := D.cmpZ hw ht wz (by omega)
    have tz : v.z < t.z := D.cmpY hv ht tY.symm (by omega)
    have zz : w.z < q.z := D.cmpX hw hq (wx.trans qX.symm) (by omega : w.y < q.y)
    omega
  · have px : p.x = 4 := by
      have h4 := h.1
      rw [hvc] at h4
      exact h4
    have qex : ¬D.Exceptional q := by
      intro eq
      obtain ⟨qx,_⟩ := D.low_exceptional hq (by change q.x ≤ 2; omega) eq
      omega
    exact ⟨px,exV,qex⟩

private theorem high_exceptional {p : Point} (hp : p ∈ D.s) (lp : ¬Low p)
    (ex : D.Exceptional p) :
    p.x = 4 ∧ ((D.row p).x = 1 ∧ D.Exceptional (D.row p) ∧ ¬ D.Exceptional (D.col p) ∨
    (D.col p).x = 1 ∧ D.Exceptional (D.col p) ∧ ¬ D.Exceptional (D.row p)) := by
  have hr0 := (D.width _ (D.row_mem p hp)).1
  have hc0 := (D.width _ (D.col_mem p hp)).1
  have hne := D.mates_x_ne hp
  have hr : (D.row p).x ≤ 2 := by
    have h := ex.1
    change ¬(p.x ≤ 2 ↔ (D.row p).x ≤ 2) at h
    change ¬p.x ≤ 2 at lp
    omega
  have hc : (D.col p).x ≤ 2 := by
    have h := ex.2
    change ¬(p.x ≤ 2 ↔ (D.col p).x ≤ 2) at h
    change ¬p.x ≤ 2 at lp
    omega
  have hx : 3 ≤ p.x := by change ¬p.x ≤ 2 at lp; omega
  rcases eq_or_ne (D.row p).x 2 with he | he
  · have hf : (D.col p).x = 1 := by omega
    obtain ⟨px,v,q⟩ := D.high_oriented hp hx he hf
    exact ⟨px, Or.inr ⟨hf,v,q⟩⟩
  · have hr1 : (D.row p).x = 1 := by omega
    have hc2 : (D.col p).x = 2 := by omega
    obtain ⟨px,v,q⟩ :=
      D.swap.high_oriented ((D.swap_s_flip p).2 hp) (show 3 ≤ (flip p).x from hx)
        (by rw [swap_row_flip]; exact hc2) (by rw [swap_col_flip]; exact hr1)
    exact ⟨px, Or.inl ⟨hr1, by simpa using v, by simpa using q⟩⟩

private theorem marked_comm (p q : Point) : D.Marked p q ↔ D.Marked q p := by
  unfold Marked Same
  tauto

private theorem marked_one {p : Point} (hp : p ∈ D.s) :
    (D.Marked p (D.row p) ∧ ¬ D.Marked p (D.col p)) ∨
    (¬D.Marked p (D.row p) ∧ D.Marked p (D.col p)) := by
  classical
  by_cases e : D.Exceptional p
  · have get_mate : (D.Exceptional (D.row p) ∧ ¬ D.Exceptional (D.col p)) ∨
          (¬ D.Exceptional (D.row p) ∧ D.Exceptional (D.col p)) := by
      by_cases h : Low p
      · rcases (D.low_exceptional hp h e).2 with hr | hc
        · exact Or.inl ⟨hr.2.1,hr.2.2⟩
        · exact Or.inr ⟨hc.2.2,hc.2.1⟩
      · rcases (D.high_exceptional hp h e).2 with hr | hc
        · exact Or.inl ⟨hr.2.1,hr.2.2⟩
        · exact Or.inr ⟨hc.2.2,hc.2.1⟩
    unfold Exceptional at e
    unfold Marked
    tauto
  · have not_both : ¬ (Same p (D.row p) ∧ Same p (D.col p)) := by
      intro ⟨hr,hc⟩
      unfold Same Low at hr hc
      have hpw := D.width p hp
      have hrw := D.width _ (D.row_mem p hp)
      have hcw := D.width _ (D.col_mem p hp)
      have h₁ := D.row_x_ne hp
      have h₂ := D.col_x_ne hp
      have h₃ := D.mates_x_ne hp
      omega
    unfold Exceptional at e
    unfold Marked
    have ne : ¬ (¬Same p (D.row p) ∧ ¬Same p (D.col p)) := e
    have e' : ¬D.Exceptional p := e
    tauto

private def colPiece : Set Point :=
  {p | p ∈ D.s ∧ D.Marked p (D.col p)}

private theorem cp_col {p : Point} (hp : p ∈ D.colPiece) :
    D.col p ∈ D.colPiece := by
  refine ⟨D.col_mem _ hp.1,?_⟩
  rw [D.col_invol p hp.1]
  exact (D.marked_comm ..).1 hp.2

private theorem cp_row {p : Point} (hp : p ∈ D.colPiece) :
    D.row p ∈ D.colPiece ∧ ¬Same p (D.row p) := by
  have h := D.marked_one hp.1
  have nm : ¬D.Marked p (D.row p) := by
    exact h.elim (fun hh => (hh.2 hp.2).elim) And.left
  have hR := D.row_mem _ hp.1
  have hm := D.marked_one hR
  refine ⟨⟨hR,?_⟩, fun s => nm (Or.inl s)⟩
  rcases hm with h | h
  · exfalso
    rw [D.row_invol _ hp.1] at h
    exact nm ((D.marked_comm ..).1 h.1)
  · exact h.2

private theorem cp_normalized : Normalized D.colPiece where
  width p hp := D.width _ hp.1
  comparable p hp q hq ne := D.cmp _ hp.1 _ hq.1 ne
  triangle_free p hp q hq r hr := D.tri _ hp.1 _ hq.1 _ hr.1
  low_mate p hp hh := by
    obtain ⟨hr,hm⟩ := D.cp_row hp
    have wz := D.row_y p hp.1
    change ¬ (p.x ≤ 2 ↔ (D.row p).x ≤ 2) at hm
    have hl : (D.row p).x ≤ 2 := by omega
    exact ⟨D.row p,hr,wz,hl,D.cmpY hr.1 hp.1 wz (by omega)⟩
  high_mate p hp hh := by
    obtain ⟨hr,hm⟩ := D.cp_row hp
    have wz := D.row_y p hp.1
    change ¬ (p.x ≤ 2 ↔ (D.row p).x ≤ 2) at hm
    have hi : 3 ≤ (D.row p).x := by omega
    exact ⟨D.row p,hr,wz,hi,D.cmpY hp.1 hr.1 wz.symm (by omega)⟩
  column_three p hp hx := by
    have hc := D.cp_col hp
    have h : Same p (D.col p) := by
      rcases hp.2 with h | h
      · exact h
      · have bad := (D.high_exceptional hp.1 (by unfold Low; omega) h.1).1
        omega
    change (p.x ≤ 2 ↔ (D.col p).x ≤ 2) at h
    have hw := (D.width _ hc.1).2
    have hn := D.col_x_ne hp.1
    exact ⟨D.col p,hc,D.col_z _ hp.1,by omega⟩
  column_two p hp hx := by
    have hc := D.cp_col hp
    have h : Same p (D.col p) := by
      rcases hp.2 with h | h
      · exact h
      · have bad := (D.low_exceptional hp.1 (by unfold Low; omega) h.1).1
        omega
    change (p.x ≤ 2 ↔ (D.col p).x ≤ 2) at h
    have hw := (D.width _ hc.1).1
    have hn := D.col_x_ne hp.1
    exact ⟨D.col p,hc,D.col_z _ hp.1,by omega⟩

private theorem cp_not_low_exception {p : Point} (hp : p ∈ D.colPiece)
    (hL : Low p) (he : D.Exceptional p) : False := by
  have hne := he.2
  have hvE : D.Exceptional (D.col p) := hp.2.elim (fun h => (hne h).elim) And.right
  obtain ⟨px,hm⟩ := D.low_exceptional hp.1 hL he
  have vX : (D.col p).x = 4 := hm.elim (fun h => (h.2.2 hvE).elim) And.left
  let v := D.col p
  let q := D.row p
  let t := D.row v
  have hv := D.cp_col hp
  obtain ⟨hq,hqm⟩ := D.cp_row hp
  obtain ⟨ht,htm⟩ := D.cp_row hv
  have qX : q.x = 3 := by
    change ¬ (p.x ≤ 2 ↔ q.x ≤ 2) at hqm
    have h := D.mates_x_ne hp.1
    change q.x ≠ v.x at h
    have hw : q.x ≤ 4 := (D.width _ hq.1).2
    change v.x = 4 at vX
    omega
  have tX : t.x = 2 := by
    change ¬ (v.x ≤ 2 ↔ t.x ≤ 2) at htm
    have h := D.mates_x_ne hv.1
    rw [show D.col v = p from D.col_invol _ hp.1] at h
    change t.x ≠ p.x at h
    have hw : 1 ≤ t.x := (D.width _ ht.1).1
    change v.x = 4 at vX
    omega
  have pvZ : p.z = v.z := (D.col_z _ hp.1).symm
  have pqY : p.y = q.y := (D.row_y _ hp.1).symm
  have vtY : v.y = t.y := (D.row_y _ hv.1).symm
  have pvY := D.cmpZ hp.1 hv.1 pvZ (show p.x < v.x by change v.x = 4 at vX; omega)
  have pqZ := D.cmpY hp.1 hq.1 pqY (show p.x < q.x by omega)
  exact no_normalized_switch D.cp_normalized hp hv hq ht px vX qX tX pvY pvZ pqY vtY pqZ
    (fun a ha haz => D.col_only _ hp.1 _ ha.1 haz)

private theorem cp_not_exception {p : Point} (hp : p ∈ D.colPiece) :
    ¬D.Exceptional p := by
  intro he
  by_cases hl : Low p
  · exact D.cp_not_low_exception hp hl he
  · have hvE : D.Exceptional (D.col p) := hp.2.elim (fun h => (he.2 h).elim) And.right
    obtain ⟨_,h⟩ := D.high_exceptional hp.1 hl he
    have vX : (D.col p).x = 1 := h.elim (fun h => (h.2.2 hvE).elim) And.left
    exact D.cp_not_low_exception (D.cp_col hp) (by unfold Low; omega) hvE

theorem no_exceptional {p : Point} (hp : p ∈ D.s) : ¬D.Exceptional p := by
  intro ex
  rcases D.marked_one hp with h | h
  · have ne : D.swap.Marked (flip p) (D.swap.col (flip p)) := by
      simpa [Marked] using h.1
    exact D.swap.cp_not_exception ⟨(D.swap_s_flip p).2 hp,ne⟩
      ((D.exceptional_swap p).2 ex)
  · exact D.cp_not_exception ⟨hp,h.2⟩ ex

#print axioms no_exceptional

end Core
end GowersLongWidthFourDescent
