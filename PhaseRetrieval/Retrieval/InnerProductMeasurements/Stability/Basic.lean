/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.Core.Stability
import PhaseRetrieval.Retrieval.InnerProductMeasurements.MagnitudeAnalysis

/-!
# Stability of magnitude measurements

Lipschitz and Hölder stable phase retrieval (SPR) for a family `Φ`, defined by applying the
general stability notions for measurement maps to its magnitude analysis operator `𝓐`. The upper
phase-Lipschitz bounds of `𝓐` are exactly the square roots of the upper frame bounds of `Φ`.
The file also introduces the `σ`-strong complement property.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- An upper frame bound `B` gives the magnitude analysis operator the upper phase-Lipschitz
bound `√B`. -/
theorem has_upper_phase_lipschitz_bound_magnitudeAnalysisOperator {Φ : I → H} {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) :
    has_upper_phase_lipschitz_bound (𝕜 := 𝕜) (𝓐 hΦ.summable) (Real.sqrt B) := by
  have h := has_upper_phase_lipschitz_bound_of_lipschitzWith (𝕜 := 𝕜)
    (Real.toNNReal_pos.2 (Real.sqrt_pos.2 hΦ.pos)) (lipschitzWith_magnitudeAnalysisOperator hΦ)
    fun ω f hω ↦ magnitudeAnalysisOperator_eq_of_phase_equivalent hΦ.summable ⟨ω, hω, rfl⟩
  rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg B)] at h

/-- The magnitude analysis operator has upper phase-Lipschitz bound `√B` exactly when `B` is an
upper frame bound. -/
theorem has_upper_phase_lipschitz_bound_magnitudeAnalysisOperator_iff {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (B : ℝ) :
    has_upper_phase_lipschitz_bound (𝕜 := 𝕜) (𝓐 hΦ) (Real.sqrt B) ↔
      is_upper_frame_bound (𝕜 := 𝕜) B Φ := by
  refine ⟨fun h ↦ ⟨Real.sqrt_pos.1 h.1, hΦ, fun f ↦ ?_⟩,
    has_upper_phase_lipschitz_bound_magnitudeAnalysisOperator⟩
  have hf := h.2 f 0
  rw [magnitudeAnalysisOperator_zero, sub_zero, phaseDistance_zero_right,
    norm_magnitudeAnalysisOperator] at hf
  calc
    ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 = ‖𝓣 hΦ f‖ ^ 2 := (norm_analysisOperator_sq_eq_tsum hΦ f).symm
    _ ≤ (Real.sqrt B * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
    _ = B * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_pos.1 h.1).le]

/-! ## Lipschitz-SPR -/

/-- `Φ` does `C`-Lipschitz-SPR if it has square summable coefficients and, with `C > 0`,
`min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖` for all `f, g`. -/
def does_lipschitz_SPR_with (Φ : I → H) (C : ℝ) : Prop :=
  ∃ hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ,
    has_lipschitz_stable_phase_retrieval (𝕜 := 𝕜) (𝓐 hΦ) C

/-- The defining inequality of `C`-Lipschitz-SPR for a family with square summable
coefficients. -/
theorem does_lipschitz_SPR_with_iff {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (C : ℝ) :
    does_lipschitz_SPR_with (𝕜 := 𝕜) Φ C ↔
      0 < C ∧ ∀ f g : H,
        min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 hΦ f - 𝓐 hΦ g‖ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hΦ, h⟩⟩

/-- `Φ` does Lipschitz-SPR if it does `C`-Lipschitz-SPR for some constant `C`. -/
def does_lipschitz_SPR (Φ : I → H) : Prop :=
  ∃ C : ℝ, does_lipschitz_SPR_with (𝕜 := 𝕜) Φ C

/-- `Φ` does `C`-Lipschitz-SPR on `s` if it has square summable coefficients and, with `C > 0`,
`min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖` for all `f, g ∈ s`. -/
def does_lipschitz_SPR_on_with (Φ : I → H) (C : ℝ) (s : Set H) : Prop :=
  ∃ hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ,
    has_lipschitz_stable_phase_retrieval_on (𝕜 := 𝕜) (𝓐 hΦ) C s

/-- The defining inequality of `C`-Lipschitz-SPR on `s` for a family with square summable
coefficients. -/
theorem does_lipschitz_SPR_on_with_iff {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (C : ℝ) (s : Set H) :
    does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s ↔
      0 < C ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 hΦ f - 𝓐 hΦ g‖ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hΦ, h⟩⟩

/-- `Φ` does Lipschitz-SPR on `s` if it does `C`-Lipschitz-SPR on `s` for some constant `C`. -/
def does_lipschitz_SPR_on (Φ : I → H) (s : Set H) : Prop :=
  ∃ C : ℝ, does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s

/-- `C`-Lipschitz-SPR on the universal set is `C`-Lipschitz-SPR. -/
theorem does_lipschitz_SPR_on_with_univ_iff (Φ : I → H) (C : ℝ) :
    does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C Set.univ ↔ does_lipschitz_SPR_with (𝕜 := 𝕜) Φ C :=
  exists_congr fun _ ↦ has_lipschitz_stable_phase_retrieval_on_univ_iff _ C

/-- Lipschitz-SPR on the universal set is Lipschitz-SPR. -/
theorem does_lipschitz_SPR_on_univ_iff (Φ : I → H) :
    does_lipschitz_SPR_on (𝕜 := 𝕜) Φ Set.univ ↔ does_lipschitz_SPR (𝕜 := 𝕜) Φ :=
  exists_congr fun C ↦ does_lipschitz_SPR_on_with_univ_iff Φ C

/-! ## Hölder-SPR -/

/-- `Φ` does `(C, γ)`-Hölder-SPR if it has square summable coefficients and, with `C > 0` and
`0 < γ ≤ 1`, `min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)`
for all `f, g`. -/
def does_holder_SPR_with (Φ : I → H) (C γ : ℝ) : Prop :=
  ∃ hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ,
    has_holder_stable_phase_retrieval (𝕜 := 𝕜) (𝓐 hΦ) C γ

/-- The defining inequality of `(C, γ)`-Hölder-SPR for a family with square summable
coefficients. -/
theorem does_holder_SPR_with_iff {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (C γ : ℝ) :
    does_holder_SPR_with (𝕜 := 𝕜) Φ C γ ↔
      0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f g : H,
        min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
          C * ‖𝓐 hΦ f - 𝓐 hΦ g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hΦ, h⟩⟩

/-- `Φ` does `γ`-Hölder-SPR if it does `(C, γ)`-Hölder-SPR for some constant `C`. -/
def does_gamma_holder_SPR_with (Φ : I → H) (γ : ℝ) : Prop :=
  ∃ C : ℝ, does_holder_SPR_with (𝕜 := 𝕜) Φ C γ

/-- `Φ` does Hölder-SPR if it does `(C, γ)`-Hölder-SPR for some constant `C` and exponent `γ`. -/
def does_holder_SPR (Φ : I → H) : Prop :=
  ∃ C γ : ℝ, does_holder_SPR_with (𝕜 := 𝕜) Φ C γ

/-- `Φ` does `(C, γ)`-Hölder-SPR on `s` if it has square summable coefficients and, with `C > 0`
and `0 < γ ≤ 1`, `min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)`
for all `f, g ∈ s`. -/
def does_holder_SPR_on_with (Φ : I → H) (C γ : ℝ) (s : Set H) : Prop :=
  ∃ hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ,
    has_holder_stable_phase_retrieval_on (𝕜 := 𝕜) (𝓐 hΦ) C γ s

/-- The defining inequality of `(C, γ)`-Hölder-SPR on `s` for a family with square summable
coefficients. -/
theorem does_holder_SPR_on_with_iff {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) (C γ : ℝ) (s : Set H) :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ s ↔
      0 < C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ f ∈ s, ∀ g ∈ s,
        min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
          C * ‖𝓐 hΦ f - 𝓐 hΦ g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hΦ, h⟩⟩

/-- `Φ` does `γ`-Hölder-SPR on `s` if it does `(C, γ)`-Hölder-SPR on `s` for some `C`. -/
def does_gamma_holder_SPR_on_with (Φ : I → H) (γ : ℝ) (s : Set H) : Prop :=
  ∃ C : ℝ, does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ s

/-- `Φ` does Hölder-SPR on `s` if it does `(C, γ)`-Hölder-SPR on `s` for some `C` and `γ`. -/
def does_holder_SPR_on (Φ : I → H) (s : Set H) : Prop :=
  ∃ C γ : ℝ, does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ s

/-- `(C, γ)`-Hölder-SPR on the universal set is `(C, γ)`-Hölder-SPR. -/
theorem does_holder_SPR_on_with_univ_iff (Φ : I → H) (C γ : ℝ) :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ Set.univ ↔
      does_holder_SPR_with (𝕜 := 𝕜) Φ C γ :=
  exists_congr fun _ ↦ has_holder_stable_phase_retrieval_on_univ_iff _ C γ

/-- Hölder-SPR on the universal set is Hölder-SPR. -/
theorem does_holder_SPR_on_univ_iff (Φ : I → H) :
    does_holder_SPR_on (𝕜 := 𝕜) Φ Set.univ ↔ does_holder_SPR (𝕜 := 𝕜) Φ :=
  exists₂_congr fun C γ ↦ does_holder_SPR_on_with_univ_iff Φ C γ

/-! ## SPR implies phase retrieval -/

/-- A family doing Lipschitz-SPR on `s` does phase retrieval on `s`. -/
theorem does_phase_retrieval_on_of_does_lipschitz_SPR_on {Φ : I → H} {s : Set H}
    (h : does_lipschitz_SPR_on (𝕜 := 𝕜) Φ s) : does_phase_retrieval_on (𝕜 := 𝕜) Φ s := by
  obtain ⟨_, hΦ, h⟩ := h
  exact (does_phase_retrieval_on_iff_is_phase_retrievable_on_magnitudeAnalysisOperator hΦ s).2
    (is_phase_retrievable_on_of_has_lipschitz_stable_phase_retrieval_on h)

/-- A family doing Lipschitz-SPR does phase retrieval. -/
theorem does_phase_retrieval_of_does_lipschitz_SPR {Φ : I → H}
    (h : does_lipschitz_SPR (𝕜 := 𝕜) Φ) : does_phase_retrieval (𝕜 := 𝕜) Φ :=
  (does_phase_retrieval_on_univ_iff Φ).1
    (does_phase_retrieval_on_of_does_lipschitz_SPR_on ((does_lipschitz_SPR_on_univ_iff Φ).2 h))

/-- A family doing Hölder-SPR on `s` does phase retrieval on `s`. -/
theorem does_phase_retrieval_on_of_does_holder_SPR_on {Φ : I → H} {s : Set H}
    (h : does_holder_SPR_on (𝕜 := 𝕜) Φ s) : does_phase_retrieval_on (𝕜 := 𝕜) Φ s := by
  obtain ⟨_, _, hΦ, h⟩ := h
  exact (does_phase_retrieval_on_iff_is_phase_retrievable_on_magnitudeAnalysisOperator hΦ s).2
    (is_phase_retrievable_on_of_has_holder_stable_phase_retrieval_on h)

/-- A family doing Hölder-SPR does phase retrieval. -/
theorem does_phase_retrieval_of_does_holder_SPR {Φ : I → H}
    (h : does_holder_SPR (𝕜 := 𝕜) Φ) : does_phase_retrieval (𝕜 := 𝕜) Φ :=
  (does_phase_retrieval_on_univ_iff Φ).1
    (does_phase_retrieval_on_of_does_holder_SPR_on ((does_holder_SPR_on_univ_iff Φ).2 h))

/-! ## Comparison of stability notions -/

/-- For `γ = 1`, `(C, γ)`-Hölder-SPR on `s` is `C`-Lipschitz-SPR on `s`. -/
theorem does_holder_SPR_on_with_one_iff {Φ : I → H} {C : ℝ} {s : Set H} :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ C 1 s ↔ does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s :=
  exists_congr fun _ ↦ has_holder_stable_phase_retrieval_on_one_iff

/-- For `γ = 1`, `(C, γ)`-Hölder-SPR is `C`-Lipschitz-SPR. -/
theorem does_holder_SPR_with_one_iff {Φ : I → H} {C : ℝ} :
    does_holder_SPR_with (𝕜 := 𝕜) Φ C 1 ↔ does_lipschitz_SPR_with (𝕜 := 𝕜) Φ C := by
  rw [← does_holder_SPR_on_with_univ_iff, ← does_lipschitz_SPR_on_with_univ_iff,
    does_holder_SPR_on_with_one_iff]

/-- For every `0 < γ ≤ 1`, `C`-Lipschitz-SPR on `s` implies `(C ^ γ, γ)`-Hölder-SPR on `s`. -/
theorem does_holder_SPR_on_with_of_does_lipschitz_SPR_on_with {Φ : I → H} {C γ : ℝ}
    {s : Set H} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (h : does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s) :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ (C ^ γ) γ s := by
  obtain ⟨hΦ, h⟩ := h
  exact ⟨hΦ, has_holder_stable_phase_retrieval_on_of_has_lipschitz_stable_phase_retrieval_on
    hγ hγ₁ h⟩

/-- For every `0 < γ ≤ 1`, `C`-Lipschitz-SPR implies `(C ^ γ, γ)`-Hölder-SPR. -/
theorem does_holder_SPR_with_of_does_lipschitz_SPR_with {Φ : I → H} {C γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (h : does_lipschitz_SPR_with (𝕜 := 𝕜) Φ C) :
    does_holder_SPR_with (𝕜 := 𝕜) Φ (C ^ γ) γ :=
  (does_holder_SPR_on_with_univ_iff Φ _ γ).1
    (does_holder_SPR_on_with_of_does_lipschitz_SPR_on_with hγ hγ₁
      ((does_lipschitz_SPR_on_with_univ_iff Φ C).2 h))

/-! ## Stability passes to closures -/

/-- For a family with an upper frame bound, `C`-Lipschitz-SPR on `s` passes to `closure s`. -/
theorem does_lipschitz_SPR_on_with_closure {Φ : I → H} {B C : ℝ} {s : Set H}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) (h : does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s) :
    does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C (closure s) := by
  obtain ⟨hΦ', h⟩ := h
  exact ⟨hΦ', has_lipschitz_stable_phase_retrieval_on_closure
    (continuous_magnitudeAnalysisOperator hΦ) h⟩

/-- For a family with an upper frame bound, `(C, γ)`-Hölder-SPR on `s` passes to `closure s`. -/
theorem does_holder_SPR_on_with_closure {Φ : I → H} {B C γ : ℝ} {s : Set H}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (h : does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ s) :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ (closure s) := by
  obtain ⟨hΦ', h⟩ := h
  exact ⟨hΦ', has_holder_stable_phase_retrieval_on_closure
    (continuous_magnitudeAnalysisOperator hΦ) h⟩

/-! ## Parseval frames -/

/-- A Parseval frame does `1`-Lipschitz-SPR on every subspace of dimension at most one. -/
theorem does_lipschitz_SPR_on_with_of_rank_le_one {Φ : I → H}
    (hΦ : is_parseval_frame (𝕜 := 𝕜) Φ) (F : Submodule 𝕜 H) (hF : Module.rank 𝕜 F ≤ 1) :
    does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ 1 (F : Set H) := by
  have hS : has_square_summable_coefficients (𝕜 := 𝕜) Φ := hΦ.upper_frame_bound.summable
  exact ⟨hS, has_lipschitz_stable_phase_retrieval_on_of_rank_le_one (𝓐 hS)
    (magnitudeAnalysisOperator_smul hS) (norm_magnitudeAnalysisOperator_of_is_parseval_frame hS hΦ)
    F hF⟩

/-- A Parseval frame does `(1, γ)`-Hölder-SPR on every subspace of dimension at most one, for
every `0 < γ ≤ 1`. -/
theorem does_holder_SPR_on_with_of_rank_le_one {Φ : I → H} {γ : ℝ}
    (hΦ : is_parseval_frame (𝕜 := 𝕜) Φ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (F : Submodule 𝕜 H) (hF : Module.rank 𝕜 F ≤ 1) :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ 1 γ (F : Set H) := by
  simpa only [Real.one_rpow] using does_holder_SPR_on_with_of_does_lipschitz_SPR_on_with hγ hγ₁
    (does_lipschitz_SPR_on_with_of_rank_le_one hΦ F hF)

/-- For a Parseval frame, if `0 ∈ s` and `s` contains a nonzero vector, every Lipschitz-SPR
constant on `s` satisfies `1 ≤ C`. -/
theorem one_le_of_does_lipschitz_SPR_on_with {Φ : I → H} {C : ℝ} {s : Set H}
    (hΦ : is_parseval_frame (𝕜 := 𝕜) Φ) (hzero : (0 : H) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s) : 1 ≤ C := by
  obtain ⟨hS, h⟩ := h
  exact one_le_of_has_lipschitz_stable_phase_retrieval_on
    (norm_magnitudeAnalysisOperator_of_is_parseval_frame hS hΦ) hzero hs h

/-- For a Parseval frame, if `0 ∈ s` and `s` contains a nonzero vector, every Hölder-SPR
constant on `s` satisfies `1 ≤ C`. -/
theorem one_le_of_does_holder_SPR_on_with {Φ : I → H} {C γ : ℝ} {s : Set H}
    (hΦ : is_parseval_frame (𝕜 := 𝕜) Φ) (hzero : (0 : H) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ s) : 1 ≤ C := by
  obtain ⟨hS, h⟩ := h
  exact one_le_of_has_holder_stable_phase_retrieval_on
    (norm_magnitudeAnalysisOperator_of_is_parseval_frame hS hΦ) hzero hs h

/-- A family has the `σ`-strong complement property if, for every subset of indices, the
restriction to that subset or its complement is a frame with lower frame bound at least `σ`. -/
def has_sigma_strong_complement_property (σ : ℝ) (Φ : I → H) : Prop :=
  ∀ (S : Set I),
    (is_frame (𝕜 := 𝕜) (fun n : S ↦ Φ n) ∧
      is_lower_frame_bound (𝕜 := 𝕜) σ (fun n : S ↦ Φ n)) ∨
    (is_frame (𝕜 := 𝕜) (fun n : (Sᶜ : Set I) ↦ Φ n) ∧
      is_lower_frame_bound (𝕜 := 𝕜) σ (fun n : (Sᶜ : Set I) ↦ Φ n))

end PhaseRetrieval.InnerProductMeasurements
