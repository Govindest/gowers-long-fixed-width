import ForbiddenTrees
import RankCompression
import IncidenceBridge

/-!
Lifting the finite width-four incidence certificates to arbitrary absolute ranks.
An incidence realization is tested in the actual chronological order of the list.
-/

namespace GowersLongForbiddenTrees

open Arxiv.«1609.08688» GowersLongWidthThree GowersLongWidthFour

private def placed (x : Cell → ℕ) (rows cols : List ℕ) (e : Cell) : Point :=
  (x e, rows[e.1]?.getD 0, cols[e.2]?.getD 0)

private theorem orderedLabels_of_time (all : List Cell) (rows cols : List ℕ)
    (x time : Cell → ℕ)
    (hx : ∀ e ∈ all, x e < 4)
    (htime : ∀ e ∈ all, ∀ f ∈ all, e ≠ f → time e ≠ time f)
    (horder : ∀ e ∈ all, ∀ f ∈ all,
      ahead (placed x rows cols e) (placed x rows cols f) = true ↔ time e < time f)
    (todo done : List Cell) (ht : todo ⊆ all) (hd : done ⊆ all)
    (hn : todo.Nodup) (hdis : ∀ e ∈ todo, e ∉ done) :
    HasOrderedLabels rows cols todo (done.map (placed x rows cols)) := by
  induction todo generalizing done with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨y,z⟩ := e
    have he : (y,z) ∈ all := ht (by simp)
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    have htes : es ⊆ all := fun _ h => ht (List.mem_cons_of_mem _ h)
    refine ⟨x (y,z), hx _ he, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
      have hef : (y,z) ≠ f := fun h => hdis _ (by simp) (h ▸ hf)
      rcases lt_or_gt_of_ne (htime _ he _ (hd hf) hef) with h | h
      · exact Or.inl ((horder _ he _ (hd hf)).mpr h)
      · exact Or.inr ((horder _ (hd hf) _ he).mpr h)
    · intro q hq r hr hpq hqr
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
      have h₁ := (horder _ he _ (hd hf)).mp hpq
      have h₂ := (horder _ (hd hf) _ (hd hk)).mp hqr
      change ahead (placed x rows cols k) (placed x rows cols (y,z)) = false
      cases hkr : ahead (placed x rows cols k) (placed x rows cols (y,z)) with
      | false => rfl
      | true =>
        have h₃ := (horder _ (hd hk) _ he).mp hkr
        omega
    · have hd' : (y,z) :: done ⊆ all := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact he
        · exact hd hf
      have hdis' : ∀ f ∈ es, f ∉ (y,z) :: done := by
        intro f hf hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hne hf
        · exact hdis f (List.mem_cons_of_mem _ hf) hmem
      exact ih ((y,z) :: done) htes hd' hn hdis'

/-- A list of cells that fits the vertex counts of its bipartition. -/
def Fits (b c : ℕ) (es : List Cell) : Prop :=
  ∀ e ∈ es, e.1 < b ∧ e.2 < c

/-- The incidence pattern of a list of cells occurs in the projection of a triple list. -/
def IncidenceRealization {b c : ℕ} (s : List (Fin 3 → ℕ)) (es : List Cell) : Prop :=
  ∃ fit : Fits b c es, ∃ ry : Fin b ↪ ℕ, ∃ cz : Fin c ↪ ℕ,
    ∀ e (he : e ∈ es),
      (incidenceGraph (Finset.univ : Finset (Fin s.length)) (Coord s 1) (Coord s 2)).Adj
        (Sum.inl (ry ⟨e.1,(fit e he).1⟩)) (Sum.inr (cz ⟨e.2,(fit e he).2⟩))

private theorem ahead_eq_majority (p q : Point) :
    ahead p q = true ↔
      (p.1 < q.1 ∧ p.2.1 < q.2.1) ∨
      (p.1 < q.1 ∧ p.2.2 < q.2.2) ∨
      (p.2.1 < q.2.1 ∧ p.2.2 < q.2.2) := by
  simp [ahead, Bool.and_eq_true, Bool.or_eq_true, or_assoc]

/-- Chronological realizations force the finite search to accept. -/
theorem hasRanks_of_incidence {b c m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s) {es : List Cell}
    (hnd : es.Nodup) (h : IncidenceRealization (b := b) (c := c) s es) :
    hasRanks b c es = true := by
  classical
  obtain ⟨fit,ry,cz,hadj⟩ := h
  obtain ⟨gy,hgy⟩ := finite_rank_compression ry
  obtain ⟨gz,hgz⟩ := finite_rank_compression cz
  let rows := List.ofFn fun i => (gy i).val
  let cols := List.ofFn fun i => (gz i).val
  have hw (e) (he : e ∈ es) :
      ∃ i : Fin s.length,
        Coord s 1 i = ry ⟨e.1,(fit e he).1⟩ ∧ Coord s 2 i = cz ⟨e.2,(fit e he).2⟩ := by
    obtain ⟨i,_,hy,hz⟩ := incidence_adj_left_right.mp (hadj e he)
    exact ⟨i,hy,hz⟩
  let index : {e : Cell // e ∈ es} → Fin s.length := fun e =>
    Classical.choose (hw e.1 e.2)
  have hsidx (e : {e : Cell // e ∈ es}) :
      Coord s 1 (index e) = ry ⟨e.1.1,(fit e.1 e.2).1⟩ ∧
      Coord s 2 (index e) = cz ⟨e.1.2,(fit e.1 e.2).2⟩ :=
    Classical.choose_spec (hw e.1 e.2)
  let time : Cell → ℕ := fun e => if he : e ∈ es then (index ⟨e,he⟩).val else 0
  let x : Cell → ℕ := fun e => if he : e ∈ es then Coord s 0 (index ⟨e,he⟩) - 1 else 0
  apply hasRanks_complete (permutation_of_ranks gy) (permutation_of_ranks gz)
  refine orderedLabels_of_time es rows cols x time ?_ ?_ ?_ es [] (fun _ h => h) (by simp) hnd (by simp)
  · intro e he
    have hx := (hb _ (List.get_mem _ _ : s.get (index ⟨e,he⟩) ∈ s)).1.2
    change Coord s 0 (index ⟨e,he⟩) ≤ 4 at hx
    simpa [x,he] using (show Coord s 0 (index ⟨e,he⟩) - 1 < 4 by omega)
  · intro e he f hf hne heq
    have hi : index ⟨e,he⟩ = index ⟨f,hf⟩ := Fin.ext (by simpa [time,he,hf] using heq)
    obtain ⟨hye,hze⟩ := hsidx ⟨e,he⟩
    obtain ⟨hyf,hzf⟩ := hsidx ⟨f,hf⟩
    rw [hi] at hye hze
    apply hne
    exact Prod.ext (congrArg Fin.val (ry.injective (hye.symm.trans hyf)))
      (congrArg Fin.val (cz.injective (hze.symm.trans hzf)))
  · intro e he f hf
    let ie := index ⟨e,he⟩
    let jf := index ⟨f,hf⟩
    obtain ⟨hye,hze⟩ := hsidx ⟨e,he⟩
    obtain ⟨hyf,hzf⟩ := hsidx ⟨f,hf⟩
    have hxe := (hb _ (List.get_mem _ _ : s.get ie ∈ s)).1.1
    have hxf := (hb _ (List.get_mem _ _ : s.get jf ∈ s)).1.1
    have relX : x e < x f ↔ Coord s 0 ie < Coord s 0 jf := by
      simp only [x, dif_pos he, dif_pos hf]
      change Coord s 0 ie - 1 < Coord s 0 jf - 1 ↔ _
      change 1 ≤ Coord s 0 ie at hxe
      change 1 ≤ Coord s 0 jf at hxf
      omega
    have relY :
        rows[e.1]?.getD 0 < rows[f.1]?.getD 0 ↔ Coord s 1 ie < Coord s 1 jf := by
      rw [hye,hyf]
      simpa [rows, List.getElem?_ofFn, (fit e he).1, (fit f hf).1] using
        hgy ⟨e.1,(fit e he).1⟩ ⟨f.1,(fit f hf).1⟩
    have relZ :
        cols[e.2]?.getD 0 < cols[f.2]?.getD 0 ↔ Coord s 2 ie < Coord s 2 jf := by
      rw [hze,hzf]
      simpa [cols, List.getElem?_ofFn, (fit e he).2, (fit f hf).2] using
        hgz ⟨e.2,(fit e he).2⟩ ⟨f.2,(fit f hf).2⟩
    simp only [ahead_eq_majority, placed, relX, relY, relZ, time, dif_pos he, dif_pos hf]
    change Majority (Coord s 0) (Coord s 1) (Coord s 2) ie jf ↔ ie < jf
    constructor
    · intro hm
      by_contra hnot
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with hlt | heq
      · have hm' := (majority_iff_lt₂ s jf ie).mpr (List.pairwise_iff_get.mp hs _ _ hlt)
        unfold Majority at hm hm'
        omega
      · rw [heq] at hm
        simp [Majority] at hm
    · exact fun hlt => (majority_iff_lt₂ s ie jf).mpr (List.pairwise_iff_get.mp hs _ _ hlt)

theorem not_incidence_t124 {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s) :
    ¬ IncidenceRealization (b := 4) (c := 4) s t124 := by
  intro h
  have htrue := hasRanks_of_incidence hs hb (by decide : t124.Nodup) h
  rw [t124_false] at htrue
  contradiction

theorem not_incidence_p2plus {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s) :
    ¬ IncidenceRealization (b := 3) (c := 5) s p2plus := by
  intro h
  have htrue := hasRanks_of_incidence hs hb (by decide : p2plus.Nodup) h
  rw [p2plus_false] at htrue
  contradiction

/-- An incidence realization with its abstract rows mapped to columns of the triple list. -/
def IncidenceRealizationSwapped {b c : ℕ} (s : List (Fin 3 → ℕ)) (es : List Cell) : Prop :=
  ∃ fit : Fits b c es, ∃ ry : Fin b ↪ ℕ, ∃ cz : Fin c ↪ ℕ,
    ∀ e (he : e ∈ es),
      (incidenceGraph (Finset.univ : Finset (Fin s.length)) (Coord s 1) (Coord s 2)).Adj
        (Sum.inl (cz ⟨e.2,(fit e he).2⟩)) (Sum.inr (ry ⟨e.1,(fit e he).1⟩))

private def swapCoords : Fin 3 ≃ Fin 3 := Equiv.swap 1 2

private def swappedList (s : List (Fin 3 → ℕ)) : List (Fin 3 → ℕ) :=
  s.map fun p => p ∘ swapCoords

private theorem swappedList_increasing {s : List (Fin 3 → ℕ)} (hs : IsIncreasing₂ s) :
    IsIncreasing₂ (swappedList s) := by
  unfold swappedList IsIncreasing₂
  rw [List.pairwise_map]
  apply hs.imp
  intro p q h
  obtain ⟨i,j,hne,hi,hj⟩ := h
  exact ⟨swapCoords.symm i,swapCoords.symm j,
    fun h => hne (swapCoords.symm.injective h), by simpa, by simpa⟩

private theorem swappedList_inRectangle {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (h : InRectangle 4 m n s) : InRectangle 4 n m (swappedList s) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨h0,h1,h2⟩ := h q hq
  exact ⟨by simpa [swapCoords, Equiv.swap_apply_of_ne_of_ne] using h0,
    by simpa [swapCoords] using h2, by simpa [swapCoords] using h1⟩

private theorem incidence_of_swapped {b c : ℕ} {s : List (Fin 3 → ℕ)} {es : List Cell}
    (h : IncidenceRealizationSwapped (b := b) (c := c) s es) :
    IncidenceRealization (b := b) (c := c) (swappedList s) es := by
  obtain ⟨fit,ry,cz,hadj⟩ := h
  refine ⟨fit,ry,cz,?_⟩
  intro e he
  obtain ⟨i,_,hy,hz⟩ := incidence_adj_left_right.mp (hadj e he)
  let j : Fin (swappedList s).length := i.cast (by simp [swappedList])
  apply incidence_adj_left_right.mpr
  refine ⟨j, Finset.mem_univ _, ?_, ?_⟩
  · change ((s.map (fun p => p ∘ swapCoords))[i.val]'(by simpa using i.isLt)) 1 = _
    rw [List.getElem_map]
    simpa [swapCoords, Coord, List.get_eq_getElem] using hz
  · change ((s.map (fun p => p ∘ swapCoords))[i.val]'(by simpa using i.isLt)) 2 = _
    rw [List.getElem_map]
    simpa [swapCoords, Coord, List.get_eq_getElem] using hy

theorem not_incidence_t124_swapped {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s) :
    ¬ IncidenceRealizationSwapped (b := 4) (c := 4) s t124 := fun h =>
  not_incidence_t124 (swappedList_increasing hs) (swappedList_inRectangle hb)
    (incidence_of_swapped h)

theorem not_incidence_p2plus_swapped {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s) :
    ¬ IncidenceRealizationSwapped (b := 3) (c := 5) s p2plus := fun h =>
  not_incidence_p2plus (swappedList_increasing hs) (swappedList_inRectangle hb)
    (incidence_of_swapped h)

#print axioms hasRanks_of_incidence
#print axioms not_incidence_t124
#print axioms not_incidence_p2plus

end GowersLongForbiddenTrees
