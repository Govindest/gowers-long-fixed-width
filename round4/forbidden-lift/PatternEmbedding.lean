import ForbiddenLift

/-!
Passing an edge-preserving injective map from a finite tree into the incidence graph
to the rank search. The two exclusions each carry a checked bipartition certificate.
-/

namespace GowersLongForbiddenTrees

open Arxiv.«1609.08688» GowersLongWidthThree GowersLongWidthFour

/-- The two sides of the natural incidence graph, with rows assigned false. -/
def rankSide : RankVertex → Bool
  | .inl _ => false
  | .inr _ => true

/-- The natural rank of a vertex within whichever side it belongs to. -/
def rankValue : RankVertex → ℕ := Sum.elim id id

theorem sides_ne_of_incidence_adj {ι : Type*} {a : Finset ι} {y z : ι → ℕ}
    {v w : RankVertex} (h : (incidenceGraph a y z).Adj v w) :
    rankSide v ≠ rankSide w := by
  cases v <;> cases w <;>
    simp_all [rankSide]

private theorem inl_rankValue {v : RankVertex} (h : rankSide v = false) :
    Sum.inl (rankValue v) = v := by
  cases v <;> simp_all [rankValue, rankSide]

private theorem inr_rankValue {v : RankVertex} (h : rankSide v = true) :
    Sum.inr (rankValue v) = v := by
  cases v <;> simp_all [rankValue, rankSide]

/-- An edge-preserving injection of a cell pattern into a projected incidence graph. -/
def PatternEmbedding {b c : ℕ} (s : List (Fin 3 → ℕ)) (es : List Cell) : Prop :=
  ∃ f : Fin b ⊕ Fin c ↪ RankVertex, ∀ i j, (i.val,j.val) ∈ es →
    (incidenceGraph (Finset.univ : Finset (Fin s.length)) (Coord s 1) (Coord s 2)).Adj
      (f (Sum.inl i)) (f (Sum.inr j))

/-- A finite pattern has only the two uniform side assignments consistent with its edges. -/
def SidesDetermined (b c : ℕ) (es : List Cell) : Prop :=
  ∀ axis : Fin b ⊕ Fin c → Bool,
    (∀ i j, (i.val,j.val) ∈ es → axis (Sum.inl i) ≠ axis (Sum.inr j)) →
    ((∀ i, axis (Sum.inl i) = false) ∧ (∀ j, axis (Sum.inr j) = true)) ∨
    ((∀ i, axis (Sum.inl i) = true) ∧ (∀ j, axis (Sum.inr j) = false))

theorem incidence_cases_of_patternEmbedding {b c : ℕ} {s : List (Fin 3 → ℕ)} {es : List Cell}
    (fit : Fits b c es) (det : SidesDetermined b c es)
    (h : PatternEmbedding (b := b) (c := c) s es) :
    IncidenceRealization (b := b) (c := c) s es ∨
      IncidenceRealizationSwapped (b := b) (c := c) s es := by
  obtain ⟨f,hf⟩ := h
  rcases det (rankSide ∘ f) (fun i j he => sides_ne_of_incidence_adj (hf i j he)) with
    ⟨hr,hc⟩ | ⟨hr,hc⟩
  · let y : Fin b ↪ ℕ :=
      ⟨fun i => rankValue (f (Sum.inl i)), fun i i' h => by
        apply Sum.inl_injective
        apply f.injective
        exact (inl_rankValue (hr i)).symm.trans
          ((congrArg Sum.inl h).trans (inl_rankValue (hr i')))⟩
    let z : Fin c ↪ ℕ :=
      ⟨fun j => rankValue (f (Sum.inr j)), fun j j' h => by
        apply Sum.inr_injective
        apply f.injective
        exact (inr_rankValue (hc j)).symm.trans
          ((congrArg Sum.inr h).trans (inr_rankValue (hc j')))⟩
    refine Or.inl ⟨fit,y,z,?_⟩
    intro e he
    let i : Fin b := ⟨e.1,(fit e he).1⟩
    let j : Fin c := ⟨e.2,(fit e he).2⟩
    change (incidenceGraph (Finset.univ : Finset (Fin s.length)) (Coord s 1) (Coord s 2)).Adj (Sum.inl (rankValue (f (Sum.inl i))))
      (Sum.inr (rankValue (f (Sum.inr j))))
    rw [inl_rankValue (hr i),inr_rankValue (hc j)]
    exact hf i j he
  · let y : Fin b ↪ ℕ :=
      ⟨fun i => rankValue (f (Sum.inl i)), fun i i' h => by
        apply Sum.inl_injective
        apply f.injective
        exact (inr_rankValue (hr i)).symm.trans
          ((congrArg Sum.inr h).trans (inr_rankValue (hr i')))⟩
    let z : Fin c ↪ ℕ :=
      ⟨fun j => rankValue (f (Sum.inr j)), fun j j' h => by
        apply Sum.inr_injective
        apply f.injective
        exact (inl_rankValue (hc j)).symm.trans
          ((congrArg Sum.inl h).trans (inl_rankValue (hc j')))⟩
    refine Or.inr ⟨fit,y,z,?_⟩
    intro e he
    let i : Fin b := ⟨e.1,(fit e he).1⟩
    let j : Fin c := ⟨e.2,(fit e he).2⟩
    change (incidenceGraph (Finset.univ : Finset (Fin s.length)) (Coord s 1) (Coord s 2)).Adj (Sum.inl (rankValue (f (Sum.inr j))))
      (Sum.inr (rankValue (f (Sum.inl i))))
    rw [inl_rankValue (hc j),inr_rankValue (hr i)]
    exact (hf i j he).symm

theorem fits_t124 : Fits 4 4 t124 := by simp [Fits, t124]

theorem fits_p2plus : Fits 3 5 p2plus := by simp [Fits, p2plus]

theorem sidesDetermined_t124 : SidesDetermined 4 4 t124 := by
  unfold SidesDetermined
  decide +kernel

theorem sidesDetermined_p2plus : SidesDetermined 3 5 p2plus := by
  unfold SidesDetermined
  decide +kernel

theorem not_patternEmbedding_t124 {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s) :
    ¬ PatternEmbedding (b := 4) (c := 4) s t124 := by
  intro h
  rcases incidence_cases_of_patternEmbedding fits_t124 sidesDetermined_t124 h with h | h
  · exact not_incidence_t124 hs hb h
  · exact not_incidence_t124_swapped hs hb h

theorem not_patternEmbedding_p2plus {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s) :
    ¬ PatternEmbedding (b := 3) (c := 5) s p2plus := by
  intro h
  rcases incidence_cases_of_patternEmbedding fits_p2plus sidesDetermined_p2plus h with h | h
  · exact not_incidence_p2plus hs hb h
  · exact not_incidence_p2plus_swapped hs hb h

#print axioms not_patternEmbedding_t124
#print axioms not_patternEmbedding_p2plus

end GowersLongForbiddenTrees
