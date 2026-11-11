/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.MeasureTheory.Density
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# The density of a lattice

A lattice `L` in a finite-dimensional real inner product space `E` has density `1 / covol L`: the
number of lattice points in the closed ball of radius `r` around the origin, divided by the volume
of this ball, tends to `1 / covol L` as `r → ∞`. In particular, the lower density of `L` is
`1 / covol L`.
-/

open MeasureTheory Filter Topology

namespace PhaseRetrieval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A lattice has density `1 / covol L`: the number of lattice points in the closed ball of radius
`r` around the origin, divided by the volume of the ball, tends to `(covol L)⁻¹`. -/
theorem tendsto_card_zlattice_inter_closedBall_div_volume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    Tendsto (fun r : ℝ ↦ (((L : Set E) ∩ Metric.closedBall 0 r).ncard : ℝ) /
        volume.real (Metric.closedBall (0 : E) r))
      atTop (𝓝 (ZLattice.covolume L)⁻¹) := by
  set d := Module.finrank ℝ E
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  have hball {r : ℝ} (hr : 0 ≤ r) :
      {x ∈ (Set.univ : Set E) | ‖x‖ ^ d ≤ r ^ d} = Metric.closedBall 0 r := by
    ext x
    simp [pow_le_pow_iff_left₀ (norm_nonneg x) hr hd]
  have h₁ : {x ∈ (Set.univ : Set E) | ‖x‖ ^ d ≤ 1} = Metric.closedBall 0 1 := by
    simpa using hball zero_le_one
  have hT := ZLattice.covolume.tendsto_card_le_div' L (X := Set.univ) (F := fun x : E ↦ ‖x‖ ^ d)
    (fun _ _ _ _ ↦ trivial) (fun x r hr ↦ by rw [norm_smul, Real.norm_of_nonneg hr, mul_pow])
    (by rw [h₁]; exact Metric.isBounded_closedBall) (by rw [h₁]; exact measurableSet_closedBall)
    (by rw [h₁, frontier_closedBall (0 : E) one_ne_zero]; exact Measure.addHaar_sphere _ _ _)
  rw [h₁] at hT
  have hV : 0 < volume.real (Metric.closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      (isCompact_closedBall 0 1).measure_lt_top.ne
  have hlim := ((hT.comp (tendsto_pow_atTop hd)).div_const
    (volume.real (Metric.closedBall (0 : E) 1)))
  rw [div_div_cancel_left' hV.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Function.comp_apply, hball hr.le, Set.inter_comm, Nat.card_coe_set_eq,
    Measure.addHaar_real_closedBall' volume 0 hr.le]
  field_simp
  rfl

/-- A lattice has lower density `1 / covol L`. -/
theorem lowerDensity_zlattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    lowerDensity (L : Set E) = ENNReal.ofReal (ZLattice.covolume L)⁻¹ := by
  have hfin (r : ℝ) : ((L : Set E) ∩ Metric.closedBall 0 r).Finite := by
    rw [Set.inter_comm]
    exact Metric.finite_isBounded_inter_isClosed
      (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance) Metric.isBounded_closedBall
      (AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup))
  refine ((ENNReal.tendsto_ofReal (tendsto_card_zlattice_inter_closedBall_div_volume L)).congr'
    ?_).liminf_eq
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hV : 0 < volume.real (Metric.closedBall (0 : E) r) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 hr).ne'
      (isCompact_closedBall 0 r).measure_lt_top.ne
  rw [ENNReal.ofReal_div_of_pos hV, ENNReal.ofReal_natCast, ofReal_measureReal
    (isCompact_closedBall 0 r).measure_lt_top.ne, ← (hfin r).cast_ncard_eq]
  rfl

end PhaseRetrieval
