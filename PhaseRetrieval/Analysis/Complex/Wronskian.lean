/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Wronskian of entire functions

The Wronskian of two functions `F, G : ℂ → ℂ` is `F G' - F' G`. Two entire functions with
vanishing Wronskian are proportional: near a
point where `F` does not vanish, the quotient `G / F` has vanishing derivative, and the identity
theorem extends the proportionality to the whole plane.
-/

namespace PhaseRetrieval

/-- The Wronskian `F G' - F' G` of two functions `ℂ → ℂ`. -/
noncomputable def wronskian (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  F z * deriv G z - deriv F z * G z

/-- Two entire functions with vanishing Wronskian are proportional. -/
theorem exists_eq_mul_of_wronskian_eq_zero {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (hF₀ : F ≠ 0) (hW : wronskian F G = 0) :
    ∃ c, ∀ z, G z = c * F z := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, F z₀ ≠ 0 := by
    by_contra! h
    exact hF₀ (funext h)
  set c := G z₀ / F z₀
  set K := fun z ↦ G z - c * F z
  have hK : Differentiable ℂ K := hG.sub (hF.const_mul c)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hF.continuous.continuousAt.eventually_ne hz₀)
  -- Near `z₀`, the quotient `K / F` has vanishing derivative, hence is constant equal to `0`.
  have hderiv : Set.EqOn (deriv (K / F)) 0 (Metric.ball z₀ ε) := by
    intro z hz
    rw [deriv_div (hK z) (hF z) (hball z hz), Pi.zero_apply, div_eq_zero_iff]
    left
    have : deriv K z = deriv G z - c * deriv F z := by
      change deriv (G - fun y ↦ c * F y) z = _
      rw [deriv_sub (hG z) ((hF z).const_mul c), deriv_const_mul c (hF z)]
    rw [this]
    simp only [K]
    have hWz : F z * deriv G z - deriv F z * G z = 0 := congrFun hW z
    linear_combination hWz
  have hev : K =ᶠ[nhds z₀] 0 := by
    filter_upwards [Metric.ball_mem_nhds z₀ hε] with z hz
    have hq := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ ε).isPreconnected
      (fun y hy ↦ ((hK y).div (hF y) (hball y hy)).differentiableWithinAt) hderiv hz
      (Metric.mem_ball_self hε)
    have hK₀ : K z₀ = 0 := by simp [K, c, div_mul_cancel₀ _ hz₀]
    rw [Pi.div_apply, Pi.div_apply, hK₀, zero_div, div_eq_zero_iff] at hq
    exact hq.resolve_right (hball z hz)
  refine ⟨c, fun z ↦ sub_eq_zero.mp ?_⟩
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun y _ ↦ hK.analyticAt y) isPreconnected_univ (Set.mem_univ z₀) hev (Set.mem_univ z)

end PhaseRetrieval
