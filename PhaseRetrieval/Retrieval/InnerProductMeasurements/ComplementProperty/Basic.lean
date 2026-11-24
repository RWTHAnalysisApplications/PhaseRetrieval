/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.FrameTheory.FiniteDimensional
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Basic

/-!
# Complement property in Hilbert spaces

The complement property and its relationship with phase retrieval in Hilbert spaces. A family
doing phase retrieval densely spans the space, is a frame when finite in finite dimensions, and
has the complement property. A finite family with the complement property, in particular one
doing phase retrieval, has at least twice the dimension minus one vectors.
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
/-- Every vector orthogonal to all vectors of a family doing phase retrieval is zero. -/
theorem orthogonal_span_eq_bot_of_does_PR {Φ : I → H} (h : does_PR (𝕜 := 𝕜) Φ) :
    (Submodule.span 𝕜 (Set.range Φ))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
  have hfΦ (n : I) : ⟪f, Φ n⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal' _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩)
  obtain ⟨α, -, h_zero⟩ := (does_PR_iff_pointwise Φ).1 h f 0 fun n ↦ by simp [hfΦ n]
  rwa [smul_zero] at h_zero

/-- A family doing phase retrieval in a Hilbert space densely spans the space. -/
theorem topologicalClosure_span_eq_top_of_does_PR {Φ : I → H} (h : does_PR (𝕜 := 𝕜) Φ) :
    Submodule.topologicalClosure (Submodule.span 𝕜 (Set.range Φ)) = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.2 (orthogonal_span_eq_bot_of_does_PR h)

omit [CompleteSpace H] in
/-- In finite dimensions, a finite family doing phase retrieval is a frame. -/
theorem is_frame_of_does_PR [FiniteDimensional 𝕜 H] [Finite I] {Φ : I → H}
    (h : does_PR (𝕜 := 𝕜) Φ) : is_frame (𝕜 := 𝕜) Φ :=
  is_frame_iff_span_eq_top.2
    (Submodule.orthogonal_eq_bot_iff.1 (orthogonal_span_eq_bot_of_does_PR h))

/-- A family that does phase retrieval has the complement property. -/
theorem has_complement_property_of_does_PR
    {Φ : I → H} (h_phase : does_PR (𝕜 := 𝕜) Φ) :
    has_complement_property (𝕜 := 𝕜) Φ := by
  rw [does_PR_iff_pointwise] at h_phase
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
    -- `f` is orthogonal to the whole family, so it has the same measurements as `0`
    obtain ⟨α, -, h_zero⟩ := h_phase f 0 fun n ↦ by
      by_cases hn : n ∈ S
      · simp [hf_inner n hn]
      · rw [hfg]
        simp [inner_smul_left, hg_inner n hn]
    rwa [smul_zero] at h_zero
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

omit [CompleteSpace H] in
private lemma finrank_le_card_of_topologicalClosure_span_image_eq_top [FiniteDimensional 𝕜 H]
    {Φ : I → H} (s : Finset I)
    (h : Submodule.topologicalClosure (Submodule.span 𝕜 (Φ '' s)) = ⊤) :
    Module.finrank 𝕜 H ≤ s.card := by
  classical
  let := FiniteDimensional.complete 𝕜 H
  rw [Submodule.topologicalClosure_eq_self, ← Finset.coe_image] at h
  calc
    Module.finrank 𝕜 H = Module.finrank 𝕜 (Submodule.span 𝕜 (s.image Φ : Set H)) := by
      rw [h, finrank_top]
    _ ≤ (s.image Φ).card := finrank_span_finset_le_card _
    _ ≤ s.card := Finset.card_image_le

omit [CompleteSpace H] in
/-- A finite family with the complement property in a finite-dimensional space has at least
twice the dimension minus one vectors. -/
theorem two_mul_finrank_sub_one_le_card_of_has_complement_property
    [FiniteDimensional 𝕜 H] [Fintype I] {Φ : I → H}
    (h : has_complement_property (𝕜 := 𝕜) Φ) :
    2 * Module.finrank 𝕜 H - 1 ≤ Fintype.card I := by
  classical
  by_contra h_lt
  -- split the indices into two parts with at most `finrank - 1` elements each
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (show min (Module.finrank 𝕜 H - 1) (Fintype.card I) ≤ (Finset.univ : Finset I).card by simp)
  have hSc := Finset.card_compl S
  rcases h S with hS' | hS'
  · have := finrank_le_card_of_topologicalClosure_span_image_eq_top S hS'
    omega
  · rw [← Finset.coe_compl] at hS'
    have := finrank_le_card_of_topologicalClosure_span_image_eq_top Sᶜ hS'
    omega

omit [CompleteSpace H] in
/-- In finite dimensions, a finite family doing phase retrieval has at least twice the dimension
minus one vectors. -/
theorem two_mul_finrank_sub_one_le_card_of_does_PR
    [FiniteDimensional 𝕜 H] [Fintype I] {Φ : I → H} (h : does_PR (𝕜 := 𝕜) Φ) :
    2 * Module.finrank 𝕜 H - 1 ≤ Fintype.card I := by
  let := FiniteDimensional.complete 𝕜 H
  exact two_mul_finrank_sub_one_le_card_of_has_complement_property
    (has_complement_property_of_does_PR h)

end PhaseRetrieval.InnerProductMeasurements
