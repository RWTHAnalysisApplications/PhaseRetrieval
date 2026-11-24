/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.Core.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Phase retrieval from inner product measurements

Phase retrieval by a family of vectors in an inner product space, globally or on a signal class,
and invariance under invertible bounded operators and nonzero rescaling. Phase retrieval persists
when the family is enlarged or reindexed.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- A family does phase retrieval if equality of its magnitude-measurement functions determines
vectors up to phase. -/
def does_PR (Φ : I → H) : Prop :=
  is_phase_retrievable (𝕜 := 𝕜) (fun f n ↦ ‖⟪f, Φ n⟫_𝕜‖)

/-- Pointwise characterization of phase retrieval by equality of all magnitude measurements. -/
theorem does_PR_iff_pointwise (Φ : I → H) :
    does_PR (𝕜 := 𝕜) Φ ↔
      ∀ f g : H,
        (∀ n : I, ‖⟪f, Φ n⟫_𝕜‖ = ‖⟪g, Φ n⟫_𝕜‖) →
          phase_equivalent (𝕜 := 𝕜) f g := by
  constructor
  · intro h f g hfg
    exact h (funext hfg)
  · intro h f g hfg
    exact h f g (fun n ↦ congrFun hfg n)

/-- A family does phase retrieval on a class `𝒞` if equality of the magnitude measurements of
two vectors in `𝒞` determines them up to phase. -/
def does_PR_on (Φ : I → H) (𝒞 : Set H) : Prop :=
  is_phase_retrievable_on (𝕜 := 𝕜) (fun f n ↦ ‖⟪f, Φ n⟫_𝕜‖) 𝒞

/-- Pointwise characterization of phase retrieval on a class by equality of all magnitude
measurements. -/
theorem does_PR_on_iff_pointwise (Φ : I → H) (𝒞 : Set H) :
    does_PR_on (𝕜 := 𝕜) Φ 𝒞 ↔
      ∀ f ∈ 𝒞, ∀ g ∈ 𝒞, (∀ n : I, ‖⟪f, Φ n⟫_𝕜‖ = ‖⟪g, Φ n⟫_𝕜‖) →
        phase_equivalent (𝕜 := 𝕜) f g := by
  constructor
  · intro h f hf g hg hfg
    exact h hf hg (funext hfg)
  · intro h f hf g hg hfg
    exact h f hf g hg (fun n ↦ congrFun hfg n)

/-- Phase retrieval on the whole space is phase retrieval. -/
theorem does_PR_on_univ_iff (Φ : I → H) :
    does_PR_on (𝕜 := 𝕜) Φ Set.univ ↔ does_PR (𝕜 := 𝕜) Φ := by
  simp [does_PR_on_iff_pointwise, does_PR_iff_pointwise]

private lemma does_PR_comp [CompleteSpace H] (e : H ≃L[𝕜] H) {Φ : I → H}
    (h : does_PR (𝕜 := 𝕜) Φ) : does_PR (𝕜 := 𝕜) (e ∘ Φ) := by
  rw [does_PR_iff_pointwise] at h ⊢
  intro f g hfg
  set A := ContinuousLinearMap.adjoint (e : H →L[𝕜] H)
  have hA (x y : H) : ⟪x, e y⟫_𝕜 = ⟪A x, y⟫_𝕜 :=
    (ContinuousLinearMap.adjoint_inner_left (e : H →L[𝕜] H) y x).symm
  obtain ⟨α, hα, heq⟩ := h (A f) (A g) fun n ↦ by
    simpa only [Function.comp_apply, hA] using hfg n
  have h₀ : A (f - α • g) = 0 := by rw [map_sub, map_smul, heq, sub_self]
  refine ⟨α, hα, sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := 𝕜)).mp ?_)⟩
  nth_rw 2 [← e.apply_symm_apply (f - α • g)]
  rw [hA, h₀, inner_zero_left]

/-- Phase retrieval is invariant under applying an invertible bounded operator to every vector of
the family. -/
theorem does_PR_comp_iff [CompleteSpace H] (e : H ≃L[𝕜] H) (Φ : I → H) :
    does_PR (𝕜 := 𝕜) (e ∘ Φ) ↔ does_PR (𝕜 := 𝕜) Φ := by
  refine ⟨fun h ↦ ?_, does_PR_comp e⟩
  have := does_PR_comp e.symm h
  rwa [← Function.comp_assoc, ContinuousLinearEquiv.symm_comp_self, Function.id_comp] at this

/-- Phase retrieval is invariant under rescaling the vectors of the family by nonzero scalars. -/
theorem does_PR_smul_iff {c : I → 𝕜} (hc : ∀ i, c i ≠ 0) (Φ : I → H) :
    does_PR (𝕜 := 𝕜) (c • Φ) ↔ does_PR (𝕜 := 𝕜) Φ := by
  have key (f g : H) (n : I) :
      ‖⟪f, (c • Φ) n⟫_𝕜‖ = ‖⟪g, (c • Φ) n⟫_𝕜‖ ↔ ‖⟪f, Φ n⟫_𝕜‖ = ‖⟪g, Φ n⟫_𝕜‖ := by
    rw [Pi.smul_apply', inner_smul_right, inner_smul_right, norm_mul, norm_mul,
      mul_right_inj' (norm_ne_zero_iff.mpr (hc n))]
  simp only [does_PR_iff_pointwise, key]

/-- If the reindexed family `Φ ∘ j` does phase retrieval on `𝒞`, then so does `Φ`. -/
theorem does_PR_on_of_comp {J : Type*} {Φ : I → H} {𝒞 : Set H} (j : J → I)
    (h : does_PR_on (𝕜 := 𝕜) (Φ ∘ j) 𝒞) : does_PR_on (𝕜 := 𝕜) Φ 𝒞 := by
  rw [does_PR_on_iff_pointwise] at h ⊢
  exact fun f hf g hg hfg ↦ h f hf g hg fun n ↦ hfg (j n)

/-- If the reindexed family `Φ ∘ j` does phase retrieval, then so does `Φ`. -/
theorem does_PR_of_comp {J : Type*} {Φ : I → H} (j : J → I)
    (h : does_PR (𝕜 := 𝕜) (Φ ∘ j)) : does_PR (𝕜 := 𝕜) Φ := by
  rw [does_PR_iff_pointwise] at h ⊢
  exact fun f g hfg ↦ h f g fun n ↦ hfg (j n)

/-- Phase retrieval is invariant under reindexing the family by an equivalence. -/
theorem does_PR_comp_equiv_iff {J : Type*} (e : J ≃ I) (Φ : I → H) :
    does_PR (𝕜 := 𝕜) (Φ ∘ e) ↔ does_PR (𝕜 := 𝕜) Φ := by
  refine ⟨does_PR_of_comp e, fun h ↦ does_PR_of_comp e.symm ?_⟩
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

end PhaseRetrieval.InnerProductMeasurements
