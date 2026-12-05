module

public import Mathlib

@[expose] public section

namespace GowersLongWidthFourDescent

structure Point where
  x : ℕ
  y : ℕ
  z : ℕ

def Ahead (p q : Point) : Prop :=
  (p.x < q.x ∧ p.y < q.y) ∨
  (p.x < q.x ∧ p.z < q.z) ∨
  (p.y < q.y ∧ p.z < q.z)

structure Normalized (s : Set Point) : Prop where
  width : ∀ p ∈ s, 1 ≤ p.x ∧ p.x ≤ 4
  comparable : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Ahead p q ∨ Ahead q p
  triangle_free : ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s,
    Ahead p q → Ahead q r → ¬ Ahead r p
  low_mate : ∀ p ∈ s, 3 ≤ p.x → ∃ q ∈ s, q.y = p.y ∧ q.x ≤ 2 ∧ q.z < p.z
  high_mate : ∀ p ∈ s, p.x ≤ 2 → ∃ q ∈ s, q.y = p.y ∧ 3 ≤ q.x ∧ p.z < q.z
  column_three : ∀ p ∈ s, p.x = 3 → ∃ q ∈ s, q.z = p.z ∧ q.x = 4
  column_two : ∀ p ∈ s, p.x = 2 → ∃ q ∈ s, q.z = p.z ∧ q.x = 1

private theorem lane {s : Set Point} (H : Normalized s) {p q : Point}
    (hp : p ∈ s) (hq : q ∈ s) (hx : p.x = q.x) :
    p.y < q.y ↔ p.z < q.z := by
  by_cases h : p = q
  · subst q
    simp
  · rcases H.comparable p hp q hq h with hh | hh <;> unfold Ahead at hh <;> omega

private theorem y_lt_of_z_tie {s : Set Point} (H : Normalized s) {p q : Point}
    (hp : p ∈ s) (hq : q ∈ s) (hx : p.x < q.x) (hz : p.z = q.z) : p.y < q.y := by
  have hn : p ≠ q := by rintro rfl; omega
  rcases H.comparable p hp q hq hn with h | h <;> unfold Ahead at h <;> omega

variable {s : Set Point} (H : Normalized s) {p v q t : Point}
variable (hp : p ∈ s) (hv : v ∈ s) (hq : q ∈ s) (ht : t ∈ s)
variable (hpX : p.x = 1) (hvX : v.x = 4) (hqX : q.x = 3) (htX : t.x = 2)
variable (hpvY : p.y < v.y) (hpvZ : p.z = v.z)
variable (hpqY : p.y = q.y) (hvtY : v.y = t.y)
variable (hqpZ : p.z < q.z) (htpZ : t.z < p.z)
variable (only : ∀ a ∈ s, a.z = p.z → a = p ∨ a = v)

private def Good (s : Set Point) (p g : Point) : Prop :=
  g ∈ s ∧ g.x = 3 ∧ g.y ≤ p.y ∧ p.z < g.z

private def Step (s : Set Point) (g g' : Point) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s,
    a.x = 4 ∧ b.x = 2 ∧ c.x = 1 ∧
    a.z = g.z ∧ b.y = a.y ∧ c.z = b.z ∧ g'.y = c.y

include H hp hv ht hpX hvX htX hpvY hpvZ hvtY only in
private theorem step_exists {g : Point} (hg : Good s p g) :
    ∃ g', Good s p g' ∧ Step s g g' ∧ g'.y < p.y := by
  obtain ⟨hgM,hgX,hgY,hgZ⟩ := hg
  obtain ⟨a,ha,haZ,haX⟩ := H.column_three g hgM hgX
  have hYa : v.y < a.y := (lane H hv ha (hvX.trans haX.symm)).2 (by omega)
  obtain ⟨b,hb,hbY,hbL,hbA⟩ := H.low_mate a ha (by omega)
  have hbZ : b.z < p.z := by
    rcases lt_trichotomy b.z p.z with h | h | h
    · exact h
    · rcases only b hb h with he | he
      · have : b.y = p.y := congrArg Point.y he
        omega
      · have : b.x = v.x := congrArg Point.x he
        omega
    · exfalso
      apply H.triangle_free g hgM v hv b hb
      · left; omega
      · right; right; omega
      · right; left; omega
  have hbX : b.x = 2 := by
    have h := H.width b hb
    by_contra hn
    have hh : p.x = b.x := by omega
    have hz := (lane H hp hb hh).1 (by omega)
    omega
  have htB : t.z < b.z := (lane H ht hb (htX.trans hbX.symm)).1 (by omega)
  obtain ⟨c,hc,hcZ,hcX⟩ := H.column_two b hb hbX
  have hcY : c.y < p.y := (lane H hc hp (hcX.trans hpX.symm)).2 (by omega)
  obtain ⟨g',hg'M,hg'Y,hg'H,hg'A⟩ := H.high_mate c hc (by omega)
  have hg'Z : p.z < g'.z := by
    rcases lt_trichotomy g'.z p.z with h | h | h
    · exfalso
      apply H.triangle_free p hp t ht g' hg'M
      · left; omega
      · right; left; omega
      · right; right; omega
    · rcases only g' hg'M h with he | he
      · have : g'.x = p.x := congrArg Point.x he
        omega
      · have : g'.y = v.y := congrArg Point.y he
        omega
    · exact h
  have hg'X : g'.x = 3 := by
    have h := H.width g' hg'M
    by_contra hn
    have hx : g'.x = v.x := by omega
    have hz := (lane H hg'M hv hx).1 (by omega)
    omega
  exact ⟨g', ⟨hg'M,hg'X,by omega,hg'Z⟩,
    ⟨a,ha,b,hb,c,hc,haX,hbX,hcX,haZ,hbY,hcZ,hg'Y⟩, by omega⟩

include H in
private theorem step_strict {g₁ g₂ g₁' g₂' : Point}
    (h₁ : Good s p g₁') (h₂ : Good s p g₂')
    (s₁ : Step s g₁ g₁') (s₂ : Step s g₂ g₂') (hz : g₁.z < g₂.z) :
    g₁'.z < g₂'.z := by
  obtain ⟨a,ha,b,hb,c,hc,ax,bx,cx,az,by',cz,gy⟩ := s₁
  obtain ⟨d,hd,e,he,f,hf,dx,ex,fx,dz,ey,fz,hy⟩ := s₂
  obtain ⟨h₁m,h₁x,_,_⟩ := h₁
  obtain ⟨h₂m,h₂x,_,_⟩ := h₂
  have i₁ := (lane H ha hd (ax.trans dx.symm)).2 (show a.z < d.z by omega)
  have i₂ := (lane H hb he (bx.trans ex.symm)).1 (show b.y < e.y by omega)
  have i₃ := (lane H hc hf (cx.trans fx.symm)).2 (show c.z < f.z by omega)
  exact (lane H h₁m h₂m (h₁x.trans h₂x.symm)).1 (by omega)

include H hp hv hq ht hpX hvX hqX htX hpvY hpvZ hpqY hvtY hqpZ only in
/-- The descent contradiction in the normalized orientation of a switch. -/
theorem no_normalized_switch : False := by
  let red (n : ℕ) := ∃ g g', Good s p g ∧ Good s p g' ∧ Step s g g' ∧
    g.z = n ∧ g'.z < n
  classical
  have hqG : Good s p q := ⟨hq,hqX,by omega,hqpZ⟩
  have lift {g : Point} (h : Good s p g) :=
    step_exists H hp hv ht hpX hvX htX hpvY hpvZ hvtY only h
  obtain ⟨q',hq'G,hqq',hq'Y⟩ := lift hqG
  have hq'Z : q'.z < q.z :=
    (lane H hq'G.1 hq (hq'G.2.1.trans hqX.symm)).1 (by omega)
  have existsRed : ∃ n, red n := ⟨q.z,q,q',hqG,hq'G,hqq',rfl,hq'Z⟩
  obtain ⟨g,g',hg,hg',hstep,hz,hlt⟩ := Nat.find_spec existsRed
  obtain ⟨g'',hg'',hstep',_⟩ := lift hg'
  have hlt' : g''.z < g'.z := step_strict H hg'' hg' hstep' hstep (by omega)
  have hR : red g'.z := ⟨g',g'',hg',hg'',hstep',rfl,hlt'⟩
  exact (Nat.not_lt_of_ge (Nat.find_min' existsRed hR)) hlt

#print axioms no_normalized_switch
end GowersLongWidthFourDescent
