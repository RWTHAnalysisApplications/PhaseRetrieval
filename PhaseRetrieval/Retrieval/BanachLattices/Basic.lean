/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.Basic

/-!
# Algebraic phase retrieval for general measurements

Phase retrieval on subsets of real or complex spaces from a measurement map `M : E → R`.
This provides the algebraic interface for lattice modulus measurements, without requiring
a norm, completeness, or a lattice structure. The basic definition allows any measurement
map; additional properties are assumed in individual results.
-/

namespace PhaseRetrieval.BanachLattices

variable {𝕜 E R : Type*} [RCLike 𝕜]

section Algebraic

variable [AddCommMonoid E] [Module 𝕜 E]

/-- Equal measurements determine vectors in `s` up to a unimodular scalar. -/
def does_phase_retrieval (M : E → R) (s : Set E) : Prop :=
  is_phase_retrievable_on (𝕜 := 𝕜) M s

/-- Phase retrieval passes to subsets. -/
theorem does_phase_retrieval_of_subset {M : E → R} {s t : Set E} (hst : s ⊆ t)
    (ht : does_phase_retrieval (𝕜 := 𝕜) M t) : does_phase_retrieval (𝕜 := 𝕜) M s :=
  is_retrievable_on_of_subset hst ht

/-- The zero subspace does phase retrieval for every measurement. -/
@[simp] theorem does_phase_retrieval_bot (M : E → R) :
    does_phase_retrieval (𝕜 := 𝕜) M ((⊥ : Submodule 𝕜 E) : Set E) :=
  fun f hf g hg _ ↦ ⟨1, norm_one, by
    rw [(Submodule.mem_bot 𝕜).mp hf, (Submodule.mem_bot 𝕜).mp hg, smul_zero]⟩

end Algebraic

section OneDimensional

variable [AddCommGroup E] [Module 𝕜 E] [AddCommGroup R] [Module ℝ R]

/-- A measurement map that scales by scalar norms and vanishes only at zero gives phase retrieval
on every subspace spanned by one vector. -/
theorem does_phase_retrieval_span_singleton
    (M : E → R) (hM_smul : ∀ (a : 𝕜) (f : E), M (a • f) = ‖a‖ • M f)
    (hM_zero : ∀ f : E, M f = 0 → f = 0) (u : E) :
    does_phase_retrieval (𝕜 := 𝕜) M (Submodule.span 𝕜 {u} : Set E) := by
  intro f hf g hg hfg
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hg
  by_cases hu : u = 0
  · subst u
    exact ⟨1, norm_one, by simp only [smul_zero]⟩
  have hab : ‖a‖ = ‖b‖ := (smul_left_inj (mt (hM_zero u) hu)).mp
    (by simpa only [hM_smul] using hfg)
  obtain ⟨α, hα, ha⟩ := RCLike.exists_norm_eq_mul_self a
  obtain ⟨β, hβ, hb⟩ := RCLike.exists_norm_eq_mul_self b
  refine ⟨α⁻¹ * β, by rw [norm_mul, norm_inv, hα, hβ, inv_one, one_mul], ?_⟩
  rw [← mul_smul, mul_assoc, ← hb, ← hab, ha, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)), one_mul]

/-- A measurement map that scales by scalar norms and vanishes only at zero gives phase retrieval
on every subspace of dimension at most one. -/
theorem does_phase_retrieval_of_rank_le_one
    (M : E → R) (hM_smul : ∀ (a : 𝕜) (f : E), M (a • f) = ‖a‖ • M f)
    (hM_zero : ∀ f : E, M f = 0 → f = 0)
    (F : Submodule 𝕜 E) (hF : Module.rank 𝕜 F ≤ 1) :
    does_phase_retrieval (𝕜 := 𝕜) M (F : Set E) := by
  obtain ⟨u, _, hu⟩ := (rank_submodule_le_one_iff F).mp hF
  exact does_phase_retrieval_of_subset hu
    (does_phase_retrieval_span_singleton M hM_smul hM_zero u)

end OneDimensional

end PhaseRetrieval.BanachLattices
