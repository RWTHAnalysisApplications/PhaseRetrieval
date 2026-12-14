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

variable (𝕜) in
/-- A family does phase retrieval if equality of its magnitude-measurement functions determines
vectors up to phase. -/
def DoesPR (Φ : I → H) : Prop :=
  IsPhaseRetrievable 𝕜 (fun f n ↦ ‖⟪f, Φ n⟫_𝕜‖)

/-- Pointwise characterization of phase retrieval by equality of all magnitude measurements. -/
theorem doesPR_iff_pointwise (Φ : I → H) :
    DoesPR 𝕜 Φ ↔
      ∀ f g : H,
        (∀ n : I, ‖⟪f, Φ n⟫_𝕜‖ = ‖⟪g, Φ n⟫_𝕜‖) →
          PhaseEquivalent 𝕜 f g := by
  constructor
  · intro h f g hfg
    exact h (funext hfg)
  · intro h f g hfg
    exact h f g (fun n ↦ congrFun hfg n)

variable (𝕜) in
/-- A family does phase retrieval on a class `𝒞` if equality of the magnitude measurements of
two vectors in `𝒞` determines them up to phase. -/
def DoesPROn (Φ : I → H) (𝒞 : Set H) : Prop :=
  IsPhaseRetrievableOn 𝕜 (fun f n ↦ ‖⟪f, Φ n⟫_𝕜‖) 𝒞

/-- Pointwise characterization of phase retrieval on a class by equality of all magnitude
measurements. -/
theorem doesPROn_iff_pointwise (Φ : I → H) (𝒞 : Set H) :
    DoesPROn 𝕜 Φ 𝒞 ↔
      ∀ f ∈ 𝒞, ∀ g ∈ 𝒞, (∀ n : I, ‖⟪f, Φ n⟫_𝕜‖ = ‖⟪g, Φ n⟫_𝕜‖) →
        PhaseEquivalent 𝕜 f g := by
  constructor
  · intro h f hf g hg hfg
    exact h hf hg (funext hfg)
  · intro h f hf g hg hfg
    exact h f hf g hg (fun n ↦ congrFun hfg n)

/-- Phase retrieval on the whole space is phase retrieval. -/
theorem doesPROn_univ_iff (Φ : I → H) :
    DoesPROn 𝕜 Φ Set.univ ↔ DoesPR 𝕜 Φ := by
  simp [doesPROn_iff_pointwise, doesPR_iff_pointwise]

private lemma doesPR_comp [CompleteSpace H] (e : H ≃L[𝕜] H) {Φ : I → H}
    (h : DoesPR 𝕜 Φ) : DoesPR 𝕜 (e ∘ Φ) := by
  rw [doesPR_iff_pointwise] at h ⊢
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
theorem doesPR_comp_iff [CompleteSpace H] (e : H ≃L[𝕜] H) (Φ : I → H) :
    DoesPR 𝕜 (e ∘ Φ) ↔ DoesPR 𝕜 Φ := by
  refine ⟨fun h ↦ ?_, doesPR_comp e⟩
  have := doesPR_comp e.symm h
  rwa [← Function.comp_assoc, ContinuousLinearEquiv.symm_comp_self, Function.id_comp] at this

/-- Phase retrieval is invariant under rescaling the vectors of the family by nonzero scalars. -/
theorem doesPR_smul_iff {c : I → 𝕜} (hc : ∀ i, c i ≠ 0) (Φ : I → H) :
    DoesPR 𝕜 (c • Φ) ↔ DoesPR 𝕜 Φ := by
  have key (f g : H) (n : I) :
      ‖⟪f, (c • Φ) n⟫_𝕜‖ = ‖⟪g, (c • Φ) n⟫_𝕜‖ ↔ ‖⟪f, Φ n⟫_𝕜‖ = ‖⟪g, Φ n⟫_𝕜‖ := by
    rw [Pi.smul_apply', inner_smul_right, inner_smul_right, norm_mul, norm_mul,
      mul_right_inj' (norm_ne_zero_iff.mpr (hc n))]
  simp only [doesPR_iff_pointwise, key]

/-- If the reindexed family `Φ ∘ j` does phase retrieval on `𝒞`, then so does `Φ`. -/
theorem doesPROn_of_comp {J : Type*} {Φ : I → H} {𝒞 : Set H} (j : J → I)
    (h : DoesPROn 𝕜 (Φ ∘ j) 𝒞) : DoesPROn 𝕜 Φ 𝒞 := by
  rw [doesPROn_iff_pointwise] at h ⊢
  exact fun f hf g hg hfg ↦ h f hf g hg fun n ↦ hfg (j n)

/-- If the reindexed family `Φ ∘ j` does phase retrieval, then so does `Φ`. -/
theorem doesPR_of_comp {J : Type*} {Φ : I → H} (j : J → I)
    (h : DoesPR 𝕜 (Φ ∘ j)) : DoesPR 𝕜 Φ := by
  rw [doesPR_iff_pointwise] at h ⊢
  exact fun f g hfg ↦ h f g fun n ↦ hfg (j n)

/-- Phase retrieval is invariant under reindexing the family by an equivalence. -/
theorem doesPR_comp_equiv_iff {J : Type*} (e : J ≃ I) (Φ : I → H) :
    DoesPR 𝕜 (Φ ∘ e) ↔ DoesPR 𝕜 Φ := by
  refine ⟨doesPR_of_comp e, fun h ↦ doesPR_of_comp e.symm ?_⟩
  rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

end PhaseRetrieval.InnerProductMeasurements
