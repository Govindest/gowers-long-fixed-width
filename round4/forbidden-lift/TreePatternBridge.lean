import PatternEmbedding
import TreeTripod
import CloseBranches
import ComponentCount

/-! The tree lemmas' eight-vertex numberings match the checked cell patterns. -/

namespace GowersLongForbiddenTrees

open Arxiv.«1609.08688» GowersLongWidthThree GowersLongWidthFour
open GowersLongTree

private def t124Indices : Fin 4 ⊕ Fin 4 → Fin 8 :=
  Sum.elim ![0,3,5,7] ![1,2,4,6]

private def t124Numbering : Fin 4 ⊕ Fin 4 ↪ Fin 8 :=
  ⟨t124Indices, by unfold Function.Injective t124Indices; decide +kernel⟩

private def p2Indices : Fin 3 ⊕ Fin 5 → Fin 8 :=
  Sum.elim ![0,2,5] ![1,3,4,6,7]

private def p2Numbering : Fin 3 ⊕ Fin 5 ↪ Fin 8 :=
  ⟨p2Indices, by unfold Function.Injective p2Indices; decide +kernel⟩

/-- Transfer a tripod in any graph admitting an injective incidence map. -/
theorem noTripod124_of_incidenceEmbedding {V : Type*} (G : SimpleGraph V)
    {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s)
    (g : V ↪ RankVertex)
    (hg : ∀ v w, G.Adj v w →
      (incidenceGraph (Finset.univ : Finset (Fin s.length)) (Coord s 1) (Coord s 2)).Adj
        (g v) (g w)) :
    ¬ Tripod124 G := by
  rintro ⟨f,h01,h02,h23,h04,h45,h56,h67⟩
  apply not_patternEmbedding_t124 hs hb
  refine ⟨(t124Numbering.trans f).trans g,?_⟩
  intro i j he
  apply hg
  fin_cases i <;> fin_cases j <;> simp [t124] at he <;>
    first | exact h01 | exact h02 | exact h23.symm | exact h04 |
      exact h45.symm | exact h56 | exact h67.symm

/-- Transfer an extended double star through an injective incidence map. -/
theorem noExtendedDoubleStar_of_incidenceEmbedding {V : Type*} (G : SimpleGraph V)
    {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s)
    (g : V ↪ RankVertex)
    (hg : ∀ v w, G.Adj v w →
      (incidenceGraph (Finset.univ : Finset (Fin s.length)) (Coord s 1) (Coord s 2)).Adj
        (g v) (g w)) :
    ¬ ExtendedDoubleStar G := by
  rintro ⟨f,h01,h21,h03,h04,h54,h26,h27⟩
  apply not_patternEmbedding_p2plus hs hb
  refine ⟨(p2Numbering.trans f).trans g,?_⟩
  intro i j he
  apply hg
  fin_cases i <;> fin_cases j <;> simp [p2plus] at he <;>
    first | exact h01 | exact h21 | exact h03 | exact h04 |
      exact h54 | exact h26 | exact h27

private theorem occupied_adj_in_univ {s : List (Fin 3 → ℕ)}
    {a : Finset (Fin s.length)} (v w : OccupiedRank a (Coord s 1) (Coord s 2))
    (hvw : (occupiedGraph a (Coord s 1) (Coord s 2)).Adj v w) :
    (incidenceGraph (Finset.univ : Finset (Fin s.length)) (Coord s 1) (Coord s 2)).Adj
      v.val w.val := by
  change (incidenceGraph a (Coord s 1) (Coord s 2)).Adj v.val w.val at hvw
  cases v with
  | mk v hv =>
    cases w with
    | mk w hw =>
      cases v <;> cases w
      all_goals try exact False.elim hvw
      all_goals
        obtain ⟨i,_,h₁,h₂⟩ := hvw
        exact ⟨i, Finset.mem_univ _, h₁,h₂⟩

/-- A tripod cannot occur in any occupied restriction of a chronological width-four list. -/
theorem noTripod124_occupied {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s) (a : Finset (Fin s.length)) :
    ¬ Tripod124 (occupiedGraph a (Coord s 1) (Coord s 2)) :=
  noTripod124_of_incidenceEmbedding _ hs hb (Function.Embedding.subtype _) occupied_adj_in_univ

/-- An extended double star cannot occur in any occupied restriction. -/
theorem noExtendedDoubleStar_occupied {m n : ℕ} {s : List (Fin 3 → ℕ)}
    (hs : IsIncreasing₂ s) (hb : InRectangle 4 m n s) (a : Finset (Fin s.length)) :
    ¬ ExtendedDoubleStar (occupiedGraph a (Coord s 1) (Coord s 2)) :=
  noExtendedDoubleStar_of_incidenceEmbedding _ hs hb (Function.Embedding.subtype _) occupied_adj_in_univ

#print axioms noTripod124_occupied
#print axioms noExtendedDoubleStar_occupied

end GowersLongForbiddenTrees
