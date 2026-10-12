/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# The lower density of a set

The lower density of a set `Z` in a real inner product space with a measure is the limit
inferior, as `r → ∞`, of the number of points of `Z` in the closed Euclidean ball of radius `r`
around the origin divided by the volume of this ball. It takes values in `ℝ≥0∞`, so it is
meaningful for every set.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace PhaseRetrieval

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- The lower density of a set `Z` around the origin: the limit inferior, as `r → ∞`, of the
number of points of `Z` in the closed Euclidean ball of radius `r` divided by the volume of this
ball. -/
noncomputable def lowerDensity [InnerProductSpace ℝ E] (Z : Set E) : ℝ≥0∞ :=
  -- The inner product space assumption is unused in the body: it ensures that balls are Euclidean,
  -- and rules out e.g. `ℝ × ℝ`, whose sup norm would count points in squares instead of discs.
  liminf (fun r : ℝ ↦ ((Z ∩ Metric.closedBall 0 r).encard : ℝ≥0∞) /
    volume (Metric.closedBall (0 : E) r)) atTop

end PhaseRetrieval
