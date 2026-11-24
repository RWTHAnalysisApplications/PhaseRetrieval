/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Natural powers of the `Lⁿ` seminorm

For a nonzero natural number `n`, the `n`-th power of the `Lⁿ` seminorm is the lower Lebesgue
integral of the `n`-th power of the pointwise extended norm. Mathlib states this with real
exponents in `eLpNorm_nnreal_pow_eq_lintegral`; here the exponent is a natural number.
-/

open MeasureTheory
open scoped ENNReal

namespace PhaseRetrieval

variable {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ENorm ε]

/-- For a nonzero natural number `n`, the `n`-th power of the `Lⁿ` seminorm is the integral of
the `n`-th power of the pointwise extended norm. -/
theorem eLpNorm_natCast_pow_eq_lintegral (μ : Measure α) (f : α → ε) {n : ℕ} (hn : n ≠ 0)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f n μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := n)
    (by exact_mod_cast hn) hf

/-- The square of the `L²` seminorm is the integral of the squared pointwise extended norm. -/
theorem eLpNorm_two_sq_eq_lintegral (μ : Measure α) (f : α → ε)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  exact_mod_cast eLpNorm_natCast_pow_eq_lintegral μ f two_ne_zero hf

end PhaseRetrieval
