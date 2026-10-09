/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.TimeFrequency.STFT.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The short-time Fourier transform on `L²`

Time-frequency shifts act on `L²` as linear isometries, and for square-integrable window and
signal the short-time Fourier transform is the `L²` inner product `V_g f (z) = ⟪π(z) g, f⟫`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private lemma timeFrequencyShift_congr_ae {f g : V → ℂ} (h : f =ᵐ[volume] g) (z : V × V) :
    timeFrequencyShift z f =ᵐ[volume] timeFrequencyShift z g := by
  filter_upwards [(measurePreserving_sub_right volume z.1).quasiMeasurePreserving.ae_eq_comp h]
    with t ht
  simp only [timeFrequencyShift_apply]
  rw [show f (t - z.1) = g (t - z.1) from ht]

/-- The time-frequency shift `π(z)` as a linear isometry of `L²`. -/
noncomputable def timeFrequencyShiftₗᵢ (z : V × V) : (V →₂[volume] ℂ) →ₗᵢ[ℂ] (V →₂[volume] ℂ) where
  toFun f := (memLp_timeFrequencyShift_iff.mpr (Lp.memLp f)).toLp (timeFrequencyShift z f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [timeFrequencyShift_congr_ae (Lp.coeFn_add f g) z] with t ht
    rw [ht]
    simp [smul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [timeFrequencyShift_congr_ae (Lp.coeFn_smul c f) z] with t ht
    rw [ht]
    simp only [timeFrequencyShift_apply, Pi.smul_apply, Circle.smul_def, smul_eq_mul]
    ring
  norm_map' f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, eLpNorm_timeFrequencyShift, Lp.norm_def]

/-- The `L²` time-frequency shift is represented by the pointwise time-frequency shift. -/
theorem coeFn_timeFrequencyShiftₗᵢ (z : V × V) (f : V →₂[volume] ℂ) :
    timeFrequencyShiftₗᵢ z f =ᵐ[volume] timeFrequencyShift z f :=
  (memLp_timeFrequencyShift_iff.mpr (Lp.memLp f)).coeFn_toLp

/-- For square-integrable window and signal, the short-time Fourier transform is the `L²` inner
product with the time-frequency shifted window. -/
theorem stft_eq_inner (g f : V →₂[volume] ℂ) (z : V × V) :
    stft g f z = ⟪timeFrequencyShiftₗᵢ z g, f⟫_ℂ := by
  rw [stft_eq_integral_mul_conj_timeFrequencyShift, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timeFrequencyShiftₗᵢ z g] with t ht
  rw [ht, RCLike.inner_apply, mul_comm]

end PhaseRetrieval
