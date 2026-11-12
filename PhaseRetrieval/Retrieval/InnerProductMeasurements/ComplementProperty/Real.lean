/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.InnerProductMeasurements.ComplementProperty.Basic

/-!
# Complement property in real Hilbert spaces

Over the real scalar field, the complement property implies phase retrieval. For families with a
lower frame bound, phase retrieval and the complement property are equivalent.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {H : Type*}
variable [NormedAddCommGroup H]
variable [InnerProductSpace ℝ H]
variable [CompleteSpace H]
variable {I : Type*}


-- Note: This Lemma also works for the complex case. It is only restricted to the real case,
--       since it is only needed for the real case.
omit [CompleteSpace H] in
private lemma mem_orthogonal_span_of_forall_inner_eq_zero {s : Set H} {f : H}
    (hf : ∀ x ∈ s, ⟪f, x⟫_ℝ = 0) : f ∈ (Submodule.span ℝ s)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro x hx
  refine Submodule.span_induction (fun x hx ↦ hf x hx) (by simp) ?_ ?_ hx
  · intro x y _ _ hx hy
    simpa [inner_add_right] using congrArg₂ (· + ·) hx hy
  · intro a x _ hx
    simpa [inner_smul_right] using congrArg (a * ·) hx

/-- A family with the complement property does phase retrieval over the real scalar field. -/
theorem does_phase_retrieval_of_has_complement_property {Φ : I → H}
    (h_complement : has_complement_property (𝕜 := ℝ) Φ) :
    does_phase_retrieval (𝕜 := ℝ) Φ := by
  rw [does_phase_retrieval_iff_pointwise]
  intro f g h_measurements
  by_contra h_phase
  let S : Set I := {n | ⟪f, Φ n⟫_ℝ = ⟪g, Φ n⟫_ℝ}
  have h_sub_ne_zero : f - g ≠ 0 := by
    intro h
    apply h_phase
    refine ⟨1, norm_one, ?_⟩
    simp [sub_eq_zero.mp h]
  have h_add_ne_zero : f + g ≠ 0 := by
    intro h
    apply h_phase
    refine ⟨-1, by simp, ?_⟩
    rw [eq_neg_of_add_eq_zero_left h]
    simp
  have h_sub_orthogonal : f - g ∈ (Submodule.span ℝ (Φ '' S))ᗮ := by
    apply mem_orthogonal_span_of_forall_inner_eq_zero
    rintro x ⟨n, hn, rfl⟩
    simp only [S, Set.mem_ofPred_eq] at hn
    simp [inner_sub_left, hn]
  have h_add_orthogonal : f + g ∈ (Submodule.span ℝ (Φ '' (Sᶜ)))ᗮ := by
    apply mem_orthogonal_span_of_forall_inner_eq_zero
    rintro x ⟨n, hn, rfl⟩
    have h_ne : ⟪f, Φ n⟫_ℝ ≠ ⟪g, Φ n⟫_ℝ := by
      simpa only [S, Set.mem_compl_iff, Set.mem_ofPred_eq] using hn
    have h_abs : |⟪f, Φ n⟫_ℝ| = |⟪g, Φ n⟫_ℝ| := by
      simpa only [Real.norm_eq_abs] using h_measurements n
    rcases abs_eq_abs.mp h_abs with h | h
    · exact (h_ne h).elim
    · simp [inner_add_left, h]
  rcases h_complement S with hS | hS
  · have h_bot : (Submodule.span ℝ (Φ '' S))ᗮ = ⊥ :=
      Submodule.topologicalClosure_eq_top_iff.mp hS
    apply h_sub_ne_zero
    simpa [h_bot] using h_sub_orthogonal
  · have h_bot : (Submodule.span ℝ (Φ '' (Sᶜ)))ᗮ = ⊥ :=
      Submodule.topologicalClosure_eq_top_iff.mp hS
    apply h_add_ne_zero
    simpa [h_bot] using h_add_orthogonal

/-- A frame in a real Hilbert space does phase retrieval if and only if it has the
complement property. -/
theorem does_phase_retrieval_iff_has_complement_property {Φ : I → H}
    (h_lower : has_lower_frame_bound (𝕜 := ℝ) Φ) :
    does_phase_retrieval (𝕜 := ℝ) Φ ↔ has_complement_property (𝕜 := ℝ) Φ := by
  have forwards : does_phase_retrieval (𝕜 := ℝ) Φ → has_complement_property (𝕜 := ℝ) Φ :=
    has_complement_property_of_does_phase_retrieval h_lower
  have backwards : has_complement_property (𝕜 := ℝ) Φ → does_phase_retrieval (𝕜 := ℝ) Φ :=
    does_phase_retrieval_of_has_complement_property
  exact Iff.intro forwards backwards

end PhaseRetrieval.InnerProductMeasurements
