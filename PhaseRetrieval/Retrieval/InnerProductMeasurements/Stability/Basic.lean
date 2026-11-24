/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.Core.Stability
import PhaseRetrieval.Retrieval.InnerProductMeasurements.MagnitudeAnalysis

/-!
# Stable phase retrieval for magnitude measurements

This file defines Lipschitz and Hölder stable phase retrieval (SPR) for a family `Φ` by
specializing the general notions to its magnitude analysis operator `𝓐`:
* Lipschitz-SPR: `min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖`.
* Hölder-SPR: `min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)`.
Both require square summable coefficients, `C > 0` and `0 < γ ≤ 1`. Predicates ending in `_with`
fix the supplied parameters, omitted parameters are existentially quantified, and `_on` variants
restrict the inequalities to `f, g ∈ s`.

It establishes that:
* SPR implies phase retrieval (PR).
* SPR yields a lower frame bound, so SPR families with an upper frame bound are frames.
* Upper phase-Lipschitz bounds of `𝓐` are exactly the square roots of upper frame bounds of `Φ`.
* Lipschitz-SPR implies Hölder-SPR, with the same constant under upper frame bound `1`.
* SPR passes to closures and to larger families.
* Parseval frames do `1`-Lipschitz-SPR on subspaces of dimension at most one, with recovery
constants at least one on sets containing zero and a nonzero vector.

The file also introduces the `σ`-strong complement property.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-! ## Lipschitz-SPR -/

/-- Specializes `has_lipschitz_SPR` to `𝓐`. `Φ` does `C`-Lipschitz-SPR if it has square summable
coefficients, `C > 0` and `min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖` for all `f, g`. -/
def does_lipschitz_SPR_with (Φ : I → H) (C : ℝ) : Prop :=
  ∃ hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ,
    has_lipschitz_SPR (𝕜 := 𝕜) (𝓐 hΦ) C

/-- The defining inequality for `C`-Lipschitz-SPR of a family with square summable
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

/-- Specializes `has_lipschitz_SPR_on` to `𝓐`. `Φ` does `C`-Lipschitz-SPR on `s` if it has square
summable coefficients, `C > 0` and `min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖` for all
`f, g ∈ s`. -/
def does_lipschitz_SPR_on_with (Φ : I → H) (C : ℝ) (s : Set H) : Prop :=
  ∃ hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ,
    has_lipschitz_SPR_on (𝕜 := 𝕜) (𝓐 hΦ) C s

/-- The defining inequality for `C`-Lipschitz-SPR on `s` of a family with square summable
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
  exists_congr fun _ ↦ has_lipschitz_SPR_on_univ_iff _ C

/-- Lipschitz-SPR on the universal set is Lipschitz-SPR. -/
theorem does_lipschitz_SPR_on_univ_iff (Φ : I → H) :
    does_lipschitz_SPR_on (𝕜 := 𝕜) Φ Set.univ ↔ does_lipschitz_SPR (𝕜 := 𝕜) Φ :=
  exists_congr fun C ↦ does_lipschitz_SPR_on_with_univ_iff Φ C

/-! ## Hölder-SPR -/

/-- Specializes `has_holder_SPR` to `𝓐`. `Φ` does `(C, γ)`-Hölder-SPR if it has square summable
coefficients, `C > 0`, `0 < γ ≤ 1` and, for all `f, g`,
`min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)`. -/
def does_holder_SPR_with (Φ : I → H) (C γ : ℝ) : Prop :=
  ∃ hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ,
    has_holder_SPR (𝕜 := 𝕜) (𝓐 hΦ) C γ

/-- The defining inequality for `(C, γ)`-Hölder-SPR of a family with square summable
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

/-- Specializes `has_holder_SPR_on` to `𝓐`. `Φ` does `(C, γ)`-Hölder-SPR on `s` if it has square
summable coefficients, `C > 0`, `0 < γ ≤ 1` and, for all `f, g ∈ s`,
`min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖𝓐 f - 𝓐 g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)`. -/
def does_holder_SPR_on_with (Φ : I → H) (C γ : ℝ) (s : Set H) : Prop :=
  ∃ hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ,
    has_holder_SPR_on (𝕜 := 𝕜) (𝓐 hΦ) C γ s

/-- The defining inequality for `(C, γ)`-Hölder-SPR on `s` of a family with square summable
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
  exists_congr fun _ ↦ has_holder_SPR_on_univ_iff _ C γ

/-- Hölder-SPR on the universal set is Hölder-SPR. -/
theorem does_holder_SPR_on_univ_iff (Φ : I → H) :
    does_holder_SPR_on (𝕜 := 𝕜) Φ Set.univ ↔ does_holder_SPR (𝕜 := 𝕜) Φ :=
  exists₂_congr fun C γ ↦ does_holder_SPR_on_with_univ_iff Φ C γ

/-! ## Upper phase-Lipschitz bounds -/

/-- An upper frame bound `B` gives the magnitude analysis operator the upper phase-Lipschitz
bound `√B`. -/
theorem has_upper_phase_lipschitz_bound_magnitudeAnalysisOperator {Φ : I → H} {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) :
    has_upper_phase_lipschitz_bound (𝕜 := 𝕜) (𝓐 hΦ.summable) (Real.sqrt B) :=
  has_upper_phase_lipschitz_bound_of_norm_sub_le (Real.sqrt_pos.2 hΦ.pos)
    (fun f g ↦ (norm_magnitudeAnalysisOperator_sub_le hΦ.summable f g).trans
      (hΦ.norm_analysisOperator_le (f - g)))
    fun ω _ hω ↦ magnitudeAnalysisOperator_eq_of_phase_equivalent hΦ.summable ⟨ω, hω, rfl⟩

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

/-! ## Comparison of stability notions -/

/-- For `γ = 1`, `(C, γ)`-Hölder-SPR on `s` is `C`-Lipschitz-SPR on `s`. -/
theorem does_holder_SPR_on_with_one_iff {Φ : I → H} {C : ℝ} {s : Set H} :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ C 1 s ↔ does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s :=
  exists_congr fun _ ↦ has_holder_SPR_on_one_iff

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
  exact ⟨hΦ, has_holder_SPR_on_of_has_lipschitz_SPR_on
    hγ hγ₁ h⟩

/-- For every `0 < γ ≤ 1`, `C`-Lipschitz-SPR implies `(C ^ γ, γ)`-Hölder-SPR. -/
theorem does_holder_SPR_with_of_does_lipschitz_SPR_with {Φ : I → H} {C γ : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (h : does_lipschitz_SPR_with (𝕜 := 𝕜) Φ C) :
    does_holder_SPR_with (𝕜 := 𝕜) Φ (C ^ γ) γ :=
  (does_holder_SPR_on_with_univ_iff Φ _ γ).1
    (does_holder_SPR_on_with_of_does_lipschitz_SPR_on_with hγ hγ₁
      ((does_lipschitz_SPR_on_with_univ_iff Φ C).2 h))

/-- For a family with upper frame bound `1` and every `0 < γ ≤ 1`, `C`-Lipschitz-SPR on `s`
implies `(C, γ)`-Hölder-SPR on `s`. -/
theorem does_holder_SPR_on_with_of_does_lipschitz_SPR_on_with_of_is_upper_frame_bound_one
    {Φ : I → H} {C γ : ℝ} {s : Set H} (hΦ : is_upper_frame_bound (𝕜 := 𝕜) 1 Φ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (h : does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s) :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ s := by
  obtain ⟨hS, h⟩ := h
  refine ⟨hS, has_holder_SPR_on_of_lipschitz_of_norm_le (fun f ↦ ?_) hγ hγ₁ h⟩
  simpa only [norm_magnitudeAnalysisOperator, Real.sqrt_one, one_mul] using
    hΦ.norm_analysisOperator_le f

/-- For a family with upper frame bound `1` and every `0 < γ ≤ 1`, `C`-Lipschitz-SPR implies
`(C, γ)`-Hölder-SPR. -/
theorem does_holder_SPR_with_of_does_lipschitz_SPR_with_of_is_upper_frame_bound_one
    {Φ : I → H} {C γ : ℝ} (hΦ : is_upper_frame_bound (𝕜 := 𝕜) 1 Φ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (h : does_lipschitz_SPR_with (𝕜 := 𝕜) Φ C) :
    does_holder_SPR_with (𝕜 := 𝕜) Φ C γ :=
  (does_holder_SPR_on_with_univ_iff Φ C γ).1
    (does_holder_SPR_on_with_of_does_lipschitz_SPR_on_with_of_is_upper_frame_bound_one hΦ hγ hγ₁
      ((does_lipschitz_SPR_on_with_univ_iff Φ C).2 h))

/-! ## SPR implies PR -/

/-- A family doing Lipschitz-SPR on `s` does PR on `s`. -/
theorem does_PR_on_of_does_lipschitz_SPR_on {Φ : I → H} {s : Set H}
    (h : does_lipschitz_SPR_on (𝕜 := 𝕜) Φ s) : does_PR_on (𝕜 := 𝕜) Φ s := by
  obtain ⟨_, hΦ, h⟩ := h
  exact (does_PR_on_iff_is_phase_retrievable_on_magnitudeAnalysisOperator hΦ s).2
    (is_phase_retrievable_on_of_has_lipschitz_SPR_on h)

/-- A family doing Lipschitz-SPR does PR. -/
theorem does_PR_of_does_lipschitz_SPR {Φ : I → H}
    (h : does_lipschitz_SPR (𝕜 := 𝕜) Φ) : does_PR (𝕜 := 𝕜) Φ :=
  (does_PR_on_univ_iff Φ).1
    (does_PR_on_of_does_lipschitz_SPR_on ((does_lipschitz_SPR_on_univ_iff Φ).2 h))

/-- A family doing Hölder-SPR on `s` does PR on `s`. -/
theorem does_PR_on_of_does_holder_SPR_on {Φ : I → H} {s : Set H}
    (h : does_holder_SPR_on (𝕜 := 𝕜) Φ s) : does_PR_on (𝕜 := 𝕜) Φ s := by
  obtain ⟨_, _, hΦ, h⟩ := h
  exact (does_PR_on_iff_is_phase_retrievable_on_magnitudeAnalysisOperator hΦ s).2
    (is_phase_retrievable_on_of_has_holder_SPR_on h)

/-- A family doing Hölder-SPR does PR. -/
theorem does_PR_of_does_holder_SPR {Φ : I → H}
    (h : does_holder_SPR (𝕜 := 𝕜) Φ) : does_PR (𝕜 := 𝕜) Φ :=
  (does_PR_on_univ_iff Φ).1
    (does_PR_on_of_does_holder_SPR_on ((does_holder_SPR_on_univ_iff Φ).2 h))

/-! ## SPR implies lower frame bounds -/

private lemma inv_sq_mul_sq_le {a b C : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (h : a ≤ C * b) :
    (C ^ 2)⁻¹ * a ^ 2 ≤ b ^ 2 := by
  rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ ha h 2

private lemma rpow_mul_sq_le_of_le_holder {a b C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ C * b ^ γ * a ^ (1 - γ)) :
    C ^ (-2 / γ) * a ^ 2 ≤ b ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_pow two_ne_zero, mul_zero]
    positivity
  have h₁ : a ^ γ ≤ C * b ^ γ := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos ha (1 - γ))
    rwa [← Real.rpow_add ha, add_sub_cancel, Real.rpow_one]
  have h₂ : a ≤ C ^ γ⁻¹ * b := by
    have := Real.rpow_le_rpow (by positivity) h₁ (inv_nonneg.2 hγ.le)
    rwa [Real.rpow_rpow_inv ha.le hγ.ne', Real.mul_rpow hC.le (by positivity),
      Real.rpow_rpow_inv hb hγ.ne'] at this
  have hC' : C ^ (-2 / γ) = ((C ^ γ⁻¹) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le, ← Real.rpow_neg hC.le]
    congr 1
    push_cast
    ring
  rw [hC']
  exact inv_sq_mul_sq_le (by positivity) ha.le h₂

/-- If `Φ` does `C`-Lipschitz-SPR, then `(C ^ 2)⁻¹` is a lower frame bound of `Φ`. -/
theorem is_lower_frame_bound_of_does_lipschitz_SPR_with {Φ : I → H} {C : ℝ}
    (h : does_lipschitz_SPR_with (𝕜 := 𝕜) Φ C) :
    is_lower_frame_bound (𝕜 := 𝕜) (C ^ 2)⁻¹ Φ := by
  obtain ⟨hΦ, hC, h⟩ := h
  refine ⟨by positivity, fun f ↦ ?_⟩
  have hf := h f 0
  rw [phaseDistance_zero_right, magnitudeAnalysisOperator_zero, sub_zero,
    norm_magnitudeAnalysisOperator] at hf
  rw [← norm_analysisOperator_sq_eq_tsum hΦ f]
  exact inv_sq_mul_sq_le hC (norm_nonneg f) hf

/-- If `Φ` does `(C, γ)`-Hölder-SPR, then `C ^ (-2 / γ)` is a lower frame bound of `Φ`. -/
theorem is_lower_frame_bound_of_does_holder_SPR_with {Φ : I → H} {C γ : ℝ}
    (h : does_holder_SPR_with (𝕜 := 𝕜) Φ C γ) :
    is_lower_frame_bound (𝕜 := 𝕜) (C ^ (-2 / γ)) Φ := by
  obtain ⟨hΦ, hC, hγ, -, h⟩ := h
  refine ⟨Real.rpow_pos_of_pos hC _, fun f ↦ ?_⟩
  have hf := h f 0
  rw [phaseDistance_zero_right, magnitudeAnalysisOperator_zero, sub_zero,
    norm_magnitudeAnalysisOperator, norm_zero, add_zero] at hf
  rw [← norm_analysisOperator_sq_eq_tsum hΦ f]
  exact rpow_mul_sq_le_of_le_holder hC hγ (norm_nonneg f) (norm_nonneg _) hf

private lemma is_frame_of_is_lower_frame_bound_of_is_upper_frame_bound {Φ : I → H} {A B : ℝ}
    (hA : is_lower_frame_bound (𝕜 := 𝕜) A Φ) (hB : is_upper_frame_bound (𝕜 := 𝕜) B Φ) :
    is_frame (𝕜 := 𝕜) Φ :=
  ⟨min A B, B, min_le_right A B, ⟨lt_min hA.pos hB.pos, fun f ↦
    (mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg _)).trans (hA.le f)⟩, hB⟩

/-- A family with an upper frame bound doing Lipschitz-SPR is a frame. -/
theorem is_frame_of_does_lipschitz_SPR {Φ : I → H} (hΦ : has_upper_frame_bound (𝕜 := 𝕜) Φ)
    (h : does_lipschitz_SPR (𝕜 := 𝕜) Φ) : is_frame (𝕜 := 𝕜) Φ := by
  obtain ⟨B, hB⟩ := hΦ
  obtain ⟨C, hC⟩ := h
  exact is_frame_of_is_lower_frame_bound_of_is_upper_frame_bound
    (is_lower_frame_bound_of_does_lipschitz_SPR_with hC) hB

/-- A family with an upper frame bound doing Hölder-SPR is a frame. -/
theorem is_frame_of_does_holder_SPR {Φ : I → H} (hΦ : has_upper_frame_bound (𝕜 := 𝕜) Φ)
    (h : does_holder_SPR (𝕜 := 𝕜) Φ) : is_frame (𝕜 := 𝕜) Φ := by
  obtain ⟨B, hB⟩ := hΦ
  obtain ⟨C, γ, hC⟩ := h
  exact is_frame_of_is_lower_frame_bound_of_is_upper_frame_bound
    (is_lower_frame_bound_of_does_holder_SPR_with hC) hB

/-! ## Stability passes to closures -/

/-- For a family with an upper frame bound, `C`-Lipschitz-SPR on `s` passes to `closure s`. -/
theorem does_lipschitz_SPR_on_with_closure {Φ : I → H} {B C : ℝ} {s : Set H}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ) (h : does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s) :
    does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C (closure s) := by
  obtain ⟨hΦ', h⟩ := h
  exact ⟨hΦ', has_lipschitz_SPR_on_closure
    (continuous_magnitudeAnalysisOperator hΦ) h⟩

/-- For a family with an upper frame bound, `(C, γ)`-Hölder-SPR on `s` passes to `closure s`. -/
theorem does_holder_SPR_on_with_closure {Φ : I → H} {B C γ : ℝ} {s : Set H}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (h : does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ s) :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ (closure s) := by
  obtain ⟨hΦ', h⟩ := h
  exact ⟨hΦ', has_holder_SPR_on_closure
    (continuous_magnitudeAnalysisOperator hΦ) h⟩

/-! ## Enlarging the family -/

private lemma norm_magnitudeAnalysisOperator_comp_sub_le {J : Type*} {Φ : I → H} {j : J → I}
    (hj : Function.Injective j) (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ)
    (hΦj : has_square_summable_coefficients (𝕜 := 𝕜) (Φ ∘ j)) (f g : H) :
    ‖𝓐 hΦj f - 𝓐 hΦj g‖ ≤ ‖𝓐 hΦ f - 𝓐 hΦ g‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_magnitudeAnalysisOperator_sub_sq_eq_tsum, norm_magnitudeAnalysisOperator_sub_sq_eq_tsum]
  have hs : Summable fun n ↦ (‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖) ^ 2 := by
    simpa [Real.norm_eq_abs, Real.rpow_two] using
      (lp.memℓp (𝓐 hΦ f - 𝓐 hΦ g)).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  exact tsum_comp_le_tsum_of_inj hs (fun _ ↦ sq_nonneg _) hj

/-- If `j` is injective, `Φ` has square summable coefficients and `Φ ∘ j` does `C`-Lipschitz-SPR
on `s`, then so does `Φ`. -/
theorem does_lipschitz_SPR_on_with_of_comp {J : Type*} {Φ : I → H} {C : ℝ} {s : Set H}
    {j : J → I} (hj : Function.Injective j) (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ)
    (h : does_lipschitz_SPR_on_with (𝕜 := 𝕜) (Φ ∘ j) C s) :
    does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s := by
  obtain ⟨hΦj, hC, h⟩ := h
  exact ⟨hΦ, hC, fun f hf g hg ↦ (h f hf g hg).trans <| mul_le_mul_of_nonneg_left
    (norm_magnitudeAnalysisOperator_comp_sub_le hj hΦ hΦj f g) hC.le⟩

/-- If `j` is injective, `Φ` has square summable coefficients and `Φ ∘ j` does
`(C, γ)`-Hölder-SPR on `s`, then so does `Φ`. -/
theorem does_holder_SPR_on_with_of_comp {J : Type*} {Φ : I → H} {C γ : ℝ} {s : Set H}
    {j : J → I} (hj : Function.Injective j) (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ)
    (h : does_holder_SPR_on_with (𝕜 := 𝕜) (Φ ∘ j) C γ s) :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ s := by
  obtain ⟨hΦj, hC, hγ, hγ₁, h⟩ := h
  refine ⟨hΦ, hC, hγ, hγ₁, fun f hf g hg ↦ (h f hf g hg).trans ?_⟩
  gcongr
  exact norm_magnitudeAnalysisOperator_comp_sub_le hj hΦ hΦj f g

/-! ## Parseval frames -/

/-- A Parseval frame does `1`-Lipschitz-SPR on every subspace of dimension at most one. -/
theorem does_lipschitz_SPR_on_with_of_rank_le_one {Φ : I → H}
    (hΦ : is_parseval_frame (𝕜 := 𝕜) Φ) (F : Submodule 𝕜 H) (hF : Module.rank 𝕜 F ≤ 1) :
    does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ 1 (F : Set H) := by
  have hS : has_square_summable_coefficients (𝕜 := 𝕜) Φ := hΦ.upper_frame_bound.summable
  exact ⟨hS, has_lipschitz_SPR_on_of_rank_le_one (𝓐 hS)
    (magnitudeAnalysisOperator_smul hS) (norm_magnitudeAnalysisOperator_of_is_parseval_frame hS hΦ)
    F hF⟩

/-- A Parseval frame does `(1, γ)`-Hölder-SPR on every subspace of dimension at most one, for
every `0 < γ ≤ 1`. -/
theorem does_holder_SPR_on_with_of_rank_le_one {Φ : I → H} {γ : ℝ}
    (hΦ : is_parseval_frame (𝕜 := 𝕜) Φ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (F : Submodule 𝕜 H) (hF : Module.rank 𝕜 F ≤ 1) :
    does_holder_SPR_on_with (𝕜 := 𝕜) Φ 1 γ (F : Set H) :=
  does_holder_SPR_on_with_of_does_lipschitz_SPR_on_with_of_is_upper_frame_bound_one
    hΦ.upper_frame_bound hγ hγ₁ (does_lipschitz_SPR_on_with_of_rank_le_one hΦ F hF)

/-- For a Parseval frame, if `0 ∈ s` and `s` contains a nonzero vector, every Lipschitz-SPR
constant on `s` satisfies `1 ≤ C`. -/
theorem one_le_of_does_lipschitz_SPR_on_with {Φ : I → H} {C : ℝ} {s : Set H}
    (hΦ : is_parseval_frame (𝕜 := 𝕜) Φ) (hzero : (0 : H) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ C s) : 1 ≤ C := by
  obtain ⟨hS, h⟩ := h
  exact one_le_of_has_lipschitz_SPR_on
    (norm_magnitudeAnalysisOperator_of_is_parseval_frame hS hΦ) hzero hs h

/-- For a Parseval frame, if `0 ∈ s` and `s` contains a nonzero vector, every Hölder-SPR
constant on `s` satisfies `1 ≤ C`. -/
theorem one_le_of_does_holder_SPR_on_with {Φ : I → H} {C γ : ℝ} {s : Set H}
    (hΦ : is_parseval_frame (𝕜 := 𝕜) Φ) (hzero : (0 : H) ∈ s) (hs : ∃ f ∈ s, f ≠ 0)
    (h : does_holder_SPR_on_with (𝕜 := 𝕜) Φ C γ s) : 1 ≤ C := by
  obtain ⟨hS, h⟩ := h
  exact one_le_of_has_holder_SPR_on
    (norm_magnitudeAnalysisOperator_of_is_parseval_frame hS hΦ) hzero hs h

/-! ## σ-strong complement property -/

/-- A family has the `σ`-strong complement property if, for every subset of indices, the
restriction to that subset or its complement is a frame with lower frame bound at least `σ`. -/
def has_sigma_strong_complement_property (σ : ℝ) (Φ : I → H) : Prop :=
  ∀ (S : Set I),
    (is_frame (𝕜 := 𝕜) (fun n : S ↦ Φ n) ∧
      is_lower_frame_bound (𝕜 := 𝕜) σ (fun n : S ↦ Φ n)) ∨
    (is_frame (𝕜 := 𝕜) (fun n : (Sᶜ : Set I) ↦ Φ n) ∧
      is_lower_frame_bound (𝕜 := 𝕜) σ (fun n : (Sᶜ : Set I) ↦ Φ n))

end PhaseRetrieval.InnerProductMeasurements
