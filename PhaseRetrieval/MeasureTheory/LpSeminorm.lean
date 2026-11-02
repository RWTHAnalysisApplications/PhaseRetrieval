/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# The `L²` seminorm

For almost everywhere strongly measurable functions, the square of the `L²` seminorm is the
integral of the squared pointwise norm.
-/

open MeasureTheory
open scoped ENNReal

namespace PhaseRetrieval

/-- For an almost everywhere strongly measurable function, the square of the `L²` seminorm
is the integral of `‖f x‖ₑ ^ 2`. -/
theorem eLpNorm_two_sq_eq_lintegral {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ENorm ε] (μ : Measure α) (f : α → ε) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero hf

end PhaseRetrieval
