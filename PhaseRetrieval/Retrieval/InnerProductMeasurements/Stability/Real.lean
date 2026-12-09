/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Stability.Basic

/-!
# Stable phase retrieval in real Hilbert spaces

Over the real scalar field, the `σ`-strong complement property of a family implies Lipschitz
stable phase retrieval (SPR) with constant `(√σ)⁻¹`.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {H : Type*}
variable [NormedAddCommGroup H]
variable [InnerProductSpace ℝ H]
variable {I : Type*}

private lemma sq_sub_le_sq_abs_sub_abs {a b : ℝ} (h : |a - b| ≤ |a + b|) :
    (a - b) ^ 2 ≤ (|a| - |b|) ^ 2 := by
  have hab : 0 ≤ a * b := by nlinarith [sq_le_sq.2 h]
  have h_abs : |a| * |b| = a * b := by rw [← abs_mul, abs_of_nonneg hab]
  nlinarith [sq_abs a, sq_abs b]

private lemma sq_norm_inner_sub_le {f g φ : H} (h : |⟪f - g, φ⟫_ℝ| ≤ |⟪f + g, φ⟫_ℝ|) :
    ‖⟪f - g, φ⟫_ℝ‖ ^ 2 ≤ (‖⟪f, φ⟫_ℝ‖ - ‖⟪g, φ⟫_ℝ‖) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs, inner_sub_left] using
    sq_sub_le_sq_abs_sub_abs (by simpa only [inner_sub_left, inner_add_left] using h)

private lemma sq_norm_inner_add_le {f g φ : H} (h : ¬ |⟪f - g, φ⟫_ℝ| ≤ |⟪f + g, φ⟫_ℝ|) :
    ‖⟪f + g, φ⟫_ℝ‖ ^ 2 ≤ (‖⟪f, φ⟫_ℝ‖ - ‖⟪g, φ⟫_ℝ‖) ^ 2 := by
  simpa only [sub_neg_eq_add, inner_neg_left, norm_neg] using
    sq_norm_inner_sub_le (g := -g) (φ := φ)
      (by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using (not_le.1 h).le)

private lemma lower_frame_bound_mul_sq_le {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := ℝ) Φ) {σ : ℝ} {S : Set I} {u f g : H}
    (hS : is_lower_frame_bound (𝕜 := ℝ) σ (fun n : S ↦ Φ n))
    (hu : ∀ n ∈ S, ‖⟪u, Φ n⟫_ℝ‖ ^ 2 ≤ (‖⟪f, Φ n⟫_ℝ‖ - ‖⟪g, Φ n⟫_ℝ‖) ^ 2) :
    σ * ‖u‖ ^ 2 ≤ ‖𝓐 hΦ f - 𝓐 hΦ g‖ ^ 2 := by
  have hs := hasSum_norm_inner_sub_norm_inner_sq hΦ f g
  have hG := hs.summable
  rw [← hs.tsum_eq]
  calc
    σ * ‖u‖ ^ 2 ≤ ∑' n : S, ‖⟪u, Φ n⟫_ℝ‖ ^ 2 := hS.le u
    _ ≤ ∑' n : S, (‖⟪f, Φ n⟫_ℝ‖ - ‖⟪g, Φ n⟫_ℝ‖) ^ 2 :=
      Summable.tsum_le_tsum (fun n ↦ hu n n.2)
        (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ hu n n.2) (hG.subtype S))
        (hG.subtype S)
    _ ≤ _ := tsum_comp_le_tsum_of_inj hG (fun _ ↦ sq_nonneg _) Subtype.val_injective

private lemma sqrt_mul_le_of_mul_sq_le {σ d x D : ℝ} (hσ : 0 ≤ σ) (hd : d ≤ x) (hx : 0 ≤ x)
    (hD : 0 ≤ D) (h : σ * x ^ 2 ≤ D ^ 2) : Real.sqrt σ * d ≤ D :=
  calc
    Real.sqrt σ * d ≤ Real.sqrt σ * x := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg σ)
    _ = Real.sqrt (σ * x ^ 2) := by rw [Real.sqrt_mul hσ, Real.sqrt_sq hx]
    _ ≤ Real.sqrt (D ^ 2) := Real.sqrt_le_sqrt h
    _ = D := Real.sqrt_sq hD

private lemma has_square_summable_coefficients_of_has_sigma_strong_complement_property
    {Φ : I → H} {σ : ℝ} (h : has_sigma_strong_complement_property (𝕜 := ℝ) σ Φ) :
    has_square_summable_coefficients (𝕜 := ℝ) Φ := by
  intro f
  rcases h Set.univ with ⟨hΦ, -⟩ | ⟨-, hσ⟩
  · obtain ⟨B, hB⟩ := hΦ.has_upper_frame_bound
    exact ((Equiv.Set.univ I).symm.summable_iff
      (f := fun n : (Set.univ : Set I) ↦ ‖⟪f, Φ n⟫_ℝ‖ ^ 2)).mpr (hB.summable f)
  · -- The complement of `Set.univ` is empty, so the lower frame bound forces `f = 0`.
    have : IsEmpty ((Set.univᶜ : Set I)) := Set.isEmpty_coe_sort.mpr Set.compl_univ
    have hf := hσ.le f
    rw [tsum_empty] at hf
    have hf' : f = 0 := norm_eq_zero.mp <| (pow_eq_zero_iff two_ne_zero).mp <|
      (nonpos_of_mul_nonpos_right hf hσ.pos).antisymm (sq_nonneg _)
    simp [hf']

/-- A family with the `σ`-strong complement property does `(√σ)⁻¹`-Lipschitz-SPR over the real
scalar field. -/
theorem does_lipschitz_SPR_with_of_has_sigma_strong_complement_property {Φ : I → H} {σ : ℝ}
    (h : has_sigma_strong_complement_property (𝕜 := ℝ) σ Φ) :
    does_lipschitz_SPR_with (𝕜 := ℝ) Φ (Real.sqrt σ)⁻¹ := by
  have hΦ := has_square_summable_coefficients_of_has_sigma_strong_complement_property h
  have hσ : 0 < σ := (h ∅).elim (fun h ↦ h.2.pos) fun h ↦ h.2.pos
  have hσ' : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  refine ⟨hΦ, inv_pos.2 hσ', fun f g ↦ ?_⟩
  rw [← div_eq_inv_mul, le_div_iff₀' hσ']
  -- split the indices by which of `f - g` and `f + g` has the smaller coefficient
  rcases h {n | |⟪f - g, Φ n⟫_ℝ| ≤ |⟪f + g, Φ n⟫_ℝ|} with hS | hS
  · exact sqrt_mul_le_of_mul_sq_le hσ.le (phaseDistance_le_norm_sub f g) (norm_nonneg _)
      (norm_nonneg _) (lower_frame_bound_mul_sq_le hΦ hS.2 fun _ hn ↦ sq_norm_inner_sub_le hn)
  · exact sqrt_mul_le_of_mul_sq_le hσ.le
      (by simpa using phaseDistance_le_norm_sub_smul f g (α := (-1 : ℝ)) (by norm_num))
      (norm_nonneg _) (norm_nonneg _)
      (lower_frame_bound_mul_sq_le hΦ hS.2 fun _ hn ↦ sq_norm_inner_add_le hn)

end PhaseRetrieval.InnerProductMeasurements
