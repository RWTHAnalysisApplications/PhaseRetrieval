/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.FrameTheory.FiniteDimensional
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Basic

/-!
# Complement property in Hilbert spaces

The complement property and its relationship with phase retrieval in Hilbert spaces.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable [CompleteSpace H]
variable {I : Type*}


/-- A family has the complement property if every subset or its complement densely spans the
space. -/
def has_complement_property (Φ : I → H) : Prop :=
  ∀ (S : Set I),
    Submodule.topologicalClosure (Submodule.span 𝕜 (Φ '' S)) = ⊤ ∨
    Submodule.topologicalClosure (Submodule.span 𝕜 (Φ '' (Sᶜ))) = ⊤

omit [CompleteSpace H] in
/-- A full-spark family with at least twice the dimension minus one vectors has the
complement property. -/
theorem has_complement_property_of_is_full_spark
    [FiniteDimensional 𝕜 H] [Fintype I] {Φ : I → H}
    (h_full_spark : is_full_spark (𝕜 := 𝕜) Φ)
    (h_card : 2 * Module.finrank 𝕜 H - 1 ≤ Fintype.card I) :
    has_complement_property (𝕜 := 𝕜) Φ := by
  classical
  intro S
  have h_sum := Finset.card_add_card_compl S.toFinset
  have h_size : Module.finrank 𝕜 H ≤ S.toFinset.card ∨
      Module.finrank 𝕜 H ≤ S.toFinsetᶜ.card := by omega
  have h_closure (s : Finset I) (hs : Module.finrank 𝕜 H ≤ s.card) :
      Submodule.topologicalClosure (Submodule.span 𝕜 (Φ '' s)) = ⊤ :=
    eq_top_mono (Submodule.le_topologicalClosure _) (h_full_spark.span_image_eq_top s hs)
  simpa only [Finset.coe_compl, Set.coe_toFinset] using
    h_size.imp (h_closure _) (h_closure _)

omit [CompleteSpace H] in
private lemma eq_zero_of_forall_inner_eq_zero {Φ : I → H}
    (h_lower : has_lower_frame_bound (𝕜 := 𝕜) Φ)
    {f : H} (hf : ∀ n : I, ⟪f, Φ n⟫_𝕜 = 0) : f = 0 := by
  obtain ⟨_, hA⟩ := h_lower
  have h_bound := hA.le f
  have h_sum : ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 = 0 := by simp [hf]
  rw [h_sum] at h_bound
  have h_norm : ‖f‖ ^ 2 = 0 := by nlinarith [hA.pos, sq_nonneg ‖f‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm)

/-- A frame that does phase retrieval has the complement property. -/
theorem has_complement_property_of_does_phase_retrieval
    {Φ : I → H} (h_lower : has_lower_frame_bound (𝕜 := 𝕜) Φ)
    (h_phase : does_phase_retrieval (𝕜 := 𝕜) Φ) :
    has_complement_property (𝕜 := 𝕜) Φ := by
  rw [does_phase_retrieval_iff_pointwise] at h_phase
  intro S
  by_contra h_complement
  push Not at h_complement
  have h_left_ne_bot : (Submodule.span 𝕜 (Φ '' S))ᗮ ≠ ⊥ := by
    intro h
    apply h_complement.1
    exact Submodule.topologicalClosure_eq_top_iff.mpr h
  have h_right_ne_bot : (Submodule.span 𝕜 (Φ '' (Sᶜ)))ᗮ ≠ ⊥ := by
    intro h
    apply h_complement.2
    exact Submodule.topologicalClosure_eq_top_iff.mpr h
  obtain ⟨f, hf, hf_ne_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_left_ne_bot
  obtain ⟨g, hg, hg_ne_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_right_ne_bot
  have hf_inner : ∀ n ∈ S, ⟪f, Φ n⟫_𝕜 = 0 := by
    intro n hn
    exact (Submodule.mem_orthogonal' _ _).mp hf _
      (Submodule.subset_span ⟨n, hn, rfl⟩)
  have hg_inner : ∀ n ∈ Sᶜ, ⟪g, Φ n⟫_𝕜 = 0 := by
    intro n hn
    exact (Submodule.mem_orthogonal' _ _).mp hg _
      (Submodule.subset_span ⟨n, hn, rfl⟩)
  have h_not_smul : ∀ a : 𝕜, f ≠ a • g := by
    intro a hfg
    apply hf_ne_zero
    apply eq_zero_of_forall_inner_eq_zero h_lower
    intro n
    by_cases hn : n ∈ S
    · exact hf_inner n hn
    · rw [hfg]
      simp [inner_smul_left, hg_inner n hn]
  have h_measurements : ∀ n : I, ‖⟪f + g, Φ n⟫_𝕜‖ = ‖⟪f - g, Φ n⟫_𝕜‖ := by
    intro n
    by_cases hn : n ∈ S
    · simp [inner_add_left, inner_sub_left, hf_inner n hn]
    · have hn' : n ∈ Sᶜ := hn
      simp [inner_add_left, inner_sub_left, hg_inner n hn']
  obtain ⟨a, ha, hfg⟩ := h_phase (f + g) (f - g) h_measurements
  have ha_ne_one : a ≠ 1 := by
    intro ha
    apply hg_ne_zero
    have hfg' := hfg
    rw [ha] at hfg'
    have hneg : g = -g := by
      apply add_left_cancel (a := f)
      simpa [sub_eq_add_neg, add_assoc] using hfg'
    have hsum : g + g = 0 := by
      calc
        g + g = g + -g := congrArg (g + ·) hneg
        _ = 0 := add_neg_cancel _
    have htwo : (2 : 𝕜) • g = 0 := by simpa [two_smul] using hsum
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have h_linear : (1 - a) • f = (-(1 + a)) • g := by
    calc
      (1 - a) • f = (f + g) - a • f - g := by module
      _ = (a • (f - g)) - a • f - g := by rw [hfg]
      _ = (-(1 + a)) • g := by module
  have h_scalar_ne_zero : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha_ne_one)
  apply h_not_smul ((1 - a)⁻¹ * (-(1 + a)))
  calc
    f = (1 - a)⁻¹ • ((1 - a) • f) := by
      rw [← mul_smul, inv_mul_cancel₀ h_scalar_ne_zero, one_smul]
    _ = ((1 - a)⁻¹ * (-(1 + a))) • g := by rw [h_linear, ← mul_smul]

end PhaseRetrieval.InnerProductMeasurements
