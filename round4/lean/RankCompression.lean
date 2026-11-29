import Mathlib

/-! Finite compression of absolute rank coordinates to a permutation. -/

namespace GowersLongForbiddenTrees

open Finset

theorem finite_rank_compression {n : ℕ} (f : Fin n ↪ ℕ) :
    ∃ g : Fin n ≃ Fin n, ∀ i j, g i < g j ↔ f i < f j := by
  let s : Finset ℕ := Finset.univ.image f
  have hcard : s.card = n := by
    simp [s, Finset.card_image_of_injective _ f.injective]
  have hf (i : Fin n) : f i ∈ s := mem_image.mpr ⟨i,mem_univ i,rfl⟩
  let ff : Fin n → s := fun i => ⟨f i,hf i⟩
  have hbij : Function.Bijective ff := by
    refine ⟨fun i j he => f.injective (congrArg Subtype.val he), ?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨i,rfl⟩
  let g := (Equiv.ofBijective ff hbij).trans (s.orderIsoOfFin hcard).symm.toEquiv
  exact ⟨g, fun i j => (s.orderIsoOfFin hcard).symm.lt_iff_lt⟩

theorem permutation_of_ranks {n : ℕ} (g : Fin n ≃ Fin n) :
    (List.ofFn (fun i => (g i).val)).Perm (List.range n) := by
  apply List.perm_ext_iff_of_nodup
    (List.nodup_ofFn.mpr (fun i j he => g.injective (Fin.ext he))) List.nodup_range |>.mpr
  intro i
  rw [List.mem_ofFn, List.mem_range]
  exact ⟨fun ⟨j,hj⟩ => hj ▸ (g j).isLt, fun hi =>
    ⟨g.symm ⟨i,hi⟩, congrArg Fin.val (g.apply_symm_apply _)⟩⟩

#print axioms finite_rank_compression
#print axioms permutation_of_ranks

end GowersLongForbiddenTrees
