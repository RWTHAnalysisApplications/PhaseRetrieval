/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.TimeFrequency.STFT.L2

/-!
# Orthogonality relations for the short-time Fourier transform

For square-integrable windows and signals, the inner products of two short-time Fourier
transforms factor as `⟪V_{g₁} f₁, V_{g₂} f₂⟫ = ⟪f₁, f₂⟫ * conj ⟪g₁, g₂⟫`.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

private lemma stftCLM_add_left (g₁ g₂ f : V →₂[volume] ℂ) :
    𝓥₂ (g₁ + g₂) f = 𝓥₂ g₁ f + 𝓥₂ g₂ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_stftCLM (g₁ + g₂) f, coeFn_stftCLM g₁ f, coeFn_stftCLM g₂ f,
    Lp.coeFn_add (𝓥₂ g₁ f) (𝓥₂ g₂ f)] with z h h₁ h₂ h₃
  rw [h, h₃, Pi.add_apply, h₁, h₂, stft_eq_inner, stft_eq_inner, stft_eq_inner, map_add,
    inner_add_left]

private lemma stftCLM_smul_left (c : ℂ) (g f : V →₂[volume] ℂ) :
    𝓥₂ (c • g) f = conj c • 𝓥₂ g f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_stftCLM (c • g) f, coeFn_stftCLM g f,
    Lp.coeFn_smul (conj c) (𝓥₂ g f)] with z h h₁ h₂
  rw [h, h₂, Pi.smul_apply, h₁, stft_eq_inner, stft_eq_inner, map_smul, inner_smul_left,
    smul_eq_mul]

/-- Moyal's formula for a single window, by polarization of the norm identity in the signal. -/
private lemma inner_stftCLM_same_window (g f₁ f₂ : V →₂[volume] ℂ) :
    ⟪𝓥₂ g f₁, 𝓥₂ g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪g, g⟫_ℂ := by
  have hn (h : V →₂[volume] ℂ) : ⟪𝓥₂ g h, 𝓥₂ g h⟫_ℂ = ⟪h, h⟫_ℂ * ⟪g, g⟫_ℂ := by
    simp only [inner_self_eq_norm_sq_to_K, norm_stftCLM]
    push_cast
    ring
  have e₁ := hn (f₁ + f₂)
  have e₂ := hn (f₁ + Complex.I • f₂)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_I] at e₁ e₂
  linear_combination (norm := ring_nf) (e₁ - hn f₁ - hn f₂ - Complex.I * (e₂ - hn f₁ - hn f₂)) / 2
  simp only [pow_three, Complex.I_mul_I, Complex.I_sq]
  ring

/-- The orthogonality relations of the short-time Fourier transform (Moyal's formula). -/
theorem inner_stftCLM (g₁ g₂ f₁ f₂ : V →₂[volume] ℂ) :
    ⟪𝓥₂ g₁ f₁, 𝓥₂ g₂ f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * conj ⟪g₁, g₂⟫_ℂ := by
  -- Polarize the single-window formula in the window.
  have hA := inner_stftCLM_same_window (f₁ := f₁) (f₂ := f₂)
  have e₁ := hA (g₁ + g₂)
  have e₂ := hA (g₁ + Complex.I • g₂)
  simp only [stftCLM_add_left, stftCLM_smul_left, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_I, map_neg] at e₁ e₂
  rw [inner_conj_symm]
  linear_combination (norm := ring_nf) (e₁ - hA g₁ - hA g₂ + Complex.I * (e₂ - hA g₁ - hA g₂)) / 2
  simp only [pow_three, Complex.I_mul_I, Complex.I_sq]
  ring

end PhaseRetrieval
