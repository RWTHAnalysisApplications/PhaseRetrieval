/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The lower density of a set

The lower density of a set `Z` in a real inner product space with a measure is the limit
inferior, as `r → ∞`, of the number of points of `Z` in the closed Euclidean ball of radius `r`
around the origin divided by the volume of this ball. It takes values in `ℝ≥0∞`, so it is
meaningful for every set.
-/

open MeasureTheory Filter
open scoped ENNReal Pointwise Topology

namespace PhaseRetrieval

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- The lower density of a set `Z` around the origin: the limit inferior, as `r → ∞`, of the
number of points of `Z` in the closed Euclidean ball of radius `r` divided by the volume of this
ball. -/
@[nolint unusedArguments]
noncomputable def lowerDensity [InnerProductSpace ℝ E] (Z : Set E) : ℝ≥0∞ :=
  -- The inner product space assumption is unused in the body: it ensures that balls are Euclidean,
  -- and rules out e.g. `ℝ × ℝ`, whose sup norm would count points in squares instead of discs.
  liminf (fun r : ℝ ↦ ((Z ∩ Metric.closedBall 0 r).encard : ℝ≥0∞) /
    volume (Metric.closedBall (0 : E) r)) atTop

omit [MeasureSpace E] in
private lemma encard_inter_closedBall_le (v : E) (Z : Set E) (r : ℝ) :
    (Z ∩ Metric.closedBall 0 (r - ‖v‖)).encard ≤ ((v +ᵥ Z) ∩ Metric.closedBall 0 r).encard := by
  rw [← (AddAction.injective v).encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨x, ⟨hxZ, hx⟩, rfl⟩
  rw [mem_closedBall_zero_iff] at hx
  refine ⟨Set.vadd_mem_vadd_set hxZ, mem_closedBall_zero_iff.mpr ?_⟩
  change ‖v + x‖ ≤ r
  linarith [norm_add_le v x]

/-- The lower density of a set is invariant under linear isometric equivalences. -/
theorem lowerDensity_image_linearIsometryEquiv [InnerProductSpace ℝ E] (e : E ≃ₗᵢ[ℝ] E)
    (Z : Set E) : lowerDensity (e '' Z) = lowerDensity Z := by
  unfold lowerDensity
  congr 1
  funext r
  have hset : e '' Z ∩ Metric.closedBall 0 r = e '' (Z ∩ Metric.closedBall 0 r) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hr⟩
      exact ⟨a, ⟨ha, by simpa using hr⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hr⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by simpa using hr⟩
  rw [hset, e.injective.encard_image]

section Translation

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

private lemma tendsto_volume_closedBall_sub_div (c : ℝ) :
    Tendsto (fun r : ℝ ↦ volume (Metric.closedBall (0 : E) (r - c)) /
      volume (Metric.closedBall (0 : E) r)) atTop (𝓝 1) := by
  have hV₀ : volume (Metric.ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hV : volume (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hlim : Tendsto (fun r : ℝ ↦ 1 - c * r⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.const_mul c).const_sub 1
  have key := ENNReal.tendsto_ofReal (hlim.pow (Module.finrank ℝ E))
  rw [one_pow, ENNReal.ofReal_one] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop c, eventually_gt_atTop 0] with r hrc hr
  rw [Measure.addHaar_closedBall _ _ (sub_nonneg.mpr hrc.le), Measure.addHaar_closedBall _ _ hr.le,
    ENNReal.mul_div_mul_right _ _ hV₀ hV, ← ENNReal.ofReal_div_of_pos (pow_pos hr _), ← div_pow,
    sub_div, div_self hr.ne', div_eq_mul_inv]

private lemma lowerDensity_le_lowerDensity_vadd (v : E) (Z : Set E) :
    lowerDensity Z ≤ lowerDensity (v +ᵥ Z) := by
  set u : ℝ → ℝ≥0∞ := fun r ↦ ((Z ∩ Metric.closedBall 0 r).encard : ℝ≥0∞) /
    volume (Metric.closedBall (0 : E) r)
  have hshift : lowerDensity Z = liminf (fun r ↦ u (r - ‖v‖)) atTop := by
    rw [← Function.comp_def, liminf_comp, map_sub_atTop_eq]
    rfl
  calc lowerDensity Z
      = liminf (fun r ↦ u (r - ‖v‖)) atTop * liminf (fun r : ℝ ↦
          volume (Metric.closedBall (0 : E) (r - ‖v‖)) / volume (Metric.closedBall (0 : E) r))
          atTop := by
        rw [(tendsto_volume_closedBall_sub_div ‖v‖).liminf_eq, mul_one, hshift]
    _ ≤ liminf (fun r ↦ u (r - ‖v‖) * (volume (Metric.closedBall (0 : E) (r - ‖v‖)) /
          volume (Metric.closedBall (0 : E) r))) atTop := ENNReal.le_liminf_mul
    _ ≤ lowerDensity (v +ᵥ Z) := by
      refine liminf_le_liminf ?_
      filter_upwards [eventually_gt_atTop ‖v‖] with r hr
      have h₀ := (Metric.measure_closedBall_pos volume (0 : E) (sub_pos.mpr hr)).ne'
      have hV := (measure_closedBall_lt_top (μ := volume) (x := (0 : E)) (r := r - ‖v‖)).ne
      simp only [u, div_eq_mul_inv]
      rw [mul_assoc, ENNReal.inv_mul_cancel_left h₀ hV]
      exact mul_le_mul_left (ENat.toENNReal_le.mpr (encard_inter_closedBall_le v Z r)) _

/-- The lower density of a set is invariant under translations. -/
theorem lowerDensity_vadd (v : E) (Z : Set E) : lowerDensity (v +ᵥ Z) = lowerDensity Z := by
  refine le_antisymm ?_ (lowerDensity_le_lowerDensity_vadd v Z)
  simpa using lowerDensity_le_lowerDensity_vadd (-v) (v +ᵥ Z)

end Translation

end PhaseRetrieval
