/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.Fourier.LpSpace

/-!
# The `L²` Fourier transform of integrable functions

Mathlib defines the Fourier transform on `L²` by extending it from Schwartz functions. We show
that for a function that is both integrable and square integrable, this `L²` Fourier transform is
represented by the Fourier integral, so that Plancherel's theorem applies to the Fourier integral
of such functions.
-/

open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private lemma integral_fourier_smul_eq_smul_fourier (G : 𝓢(V, ℂ)) {φ : V → ℂ}
    (hφ : Integrable φ) :
    ∫ x, 𝓕 (G : V → ℂ) x • φ x = ∫ x, G x • 𝓕 φ x := by
  have hflip : (innerₗ V).flip = innerₗ V := by
    ext v w
    exact real_inner_comm v w
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar
    continuous_inner (G.integrable (μ := volume)) hφ (L := innerₗ V)
  rwa [hflip] at h

/-- For an integrable and square-integrable function, the `L²` Fourier transform is represented by
the Fourier integral. -/
theorem coeFn_fourier_toLp {φ : V → ℂ} (h₁ : Integrable φ) (h₂ : MemLp φ 2) :
    ⇑(𝓕 (h₂.toLp φ) : V →₂[volume] ℂ) =ᵐ[volume] 𝓕 φ := by
  have hcont : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h₁
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hcont.locallyIntegrable fun g hg hgc ↦ ?_
  -- Test both sides against the Schwartz function `G = g`, viewed as complex valued.
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set G : 𝓢(V, ℂ) := hg₁.toSchwartzMap hg₂
  have hG (x : V) (c : ℂ) : g x • c = G x • c := by
    simp only [G, HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
  calc ∫ x, g x • (𝓕 (h₂.toLp φ) : V →₂[volume] ℂ) x
      = 𝓕 (Lp.toTemperedDistribution (h₂.toLp φ)) G := by
        rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]
        simp only [hG]
    _ = ∫ x, 𝓕 (G : V → ℂ) x • φ x := by
        rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx, SchwartzMap.fourier_coe]
    _ = ∫ x, g x • 𝓕 φ x := by
        simp only [integral_fourier_smul_eq_smul_fourier G h₁, hG]

end PhaseRetrieval
