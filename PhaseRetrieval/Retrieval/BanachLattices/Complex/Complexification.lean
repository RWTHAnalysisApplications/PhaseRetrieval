/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.BanachLattices.Complex.Basic

/-!
# A conjugation obstruction to complex phase retrieval

The complex span of a real subspace of self-adjoint vectors of dimension at least two
fails phase retrieval: conjugation preserves modulus but need not preserve phase equivalence.
-/

namespace PhaseRetrieval.BanachLattices.Complex

open scoped ComplexStarModule

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable [StarAddMonoid E] [StarModule ℂ E]

private lemma not_phase_equivalent_add_I_smul (u v : selfAdjoint E)
    (h : LinearIndependent ℝ ![(u : E), (v : E)]) :
    ¬ phase_equivalent (𝕜 := ℂ) ((u : E) + Complex.I • (v : E))
      ((u : E) - Complex.I • (v : E)) := by
  rintro ⟨a, _, ha⟩
  have hre : (u : E) = a.re • (u : E) + a.im • (v : E) := by
    simpa [realPart_smul, map_add, map_sub] using
      congrArg (fun x : E ↦ (ℜ x : E)) ha
  have him : (v : E) = -(a.re • (v : E)) + a.im • (u : E) := by
    simpa [imaginaryPart_smul, map_add, map_sub] using
      congrArg (fun x : E ↦ (ℑ x : E)) ha
  have hreal := h.eq_of_pair (s := 1) (t := 0) (by simpa using hre)
  have himag := h.eq_of_pair (s := 0) (t := 1) (s' := a.im) (t' := -a.re)
    (by simpa [add_comm] using him)
  linarith [hreal.1, himag.2]

variable [Lattice (selfAdjoint E)] [IsOrderedAddMonoid (selfAdjoint E)]
variable [ComplexVectorLattice E]

/-- A complex subspace containing two real-linearly independent self-adjoint vectors
fails phase retrieval. -/
theorem not_does_phase_retrieval_of_linearIndependent_selfAdjoint
    (F : Submodule ℂ E) (u v : selfAdjoint E) (hu : (u : E) ∈ F) (hv : (v : E) ∈ F)
    (h : LinearIndependent ℝ ![(u : E), (v : E)]) :
    ¬ does_phase_retrieval (F : Set E) := by
  intro hF
  have hmod : ComplexVectorLattice.modulus ((u : E) + Complex.I • (v : E)) =
      ComplexVectorLattice.modulus ((u : E) - Complex.I • (v : E)) := by
    simpa [star_add, star_smul, u.property.star_eq, v.property.star_eq, sub_eq_add_neg] using
      (ComplexVectorLattice.modulus_star ((u : E) + Complex.I • (v : E))).symm
  exact not_phase_equivalent_add_I_smul u v h
    (hF (F.add_mem hu (F.smul_mem Complex.I hv))
      (F.sub_mem hu (F.smul_mem Complex.I hv)) hmod)

/-- The complex span of a real subspace of self-adjoint vectors of dimension at least two
fails phase retrieval. -/
theorem not_does_phase_retrieval_span_of_one_lt_rank
    (F : Submodule ℝ E) (hsa : ∀ u ∈ F, IsSelfAdjoint u) (hF : 1 < Module.rank ℝ F) :
    ¬ does_phase_retrieval (Submodule.span ℂ (F : Set E) : Set E) := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank
    (n := 2) (Cardinal.two_le_iff_one_lt.mpr hF)
  have hpair : LinearIndependent ℝ ![(w 0 : E), (w 1 : E)] := by
    convert hw.map' F.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective) using 1
    all_goals first | rfl | (ext i; fin_cases i <;> rfl)
  exact not_does_phase_retrieval_of_linearIndependent_selfAdjoint _
    ⟨w 0, hsa _ (w 0).property⟩ ⟨w 1, hsa _ (w 1).property⟩
    (Submodule.subset_span (w 0).property) (Submodule.subset_span (w 1).property) hpair

end PhaseRetrieval.BanachLattices.Complex
