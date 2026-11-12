/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.LinearAlgebra.ZLattice.ParallelLines
import PhaseRetrieval.Retrieval.InnerProductMeasurements.STFT.Basic

/-!
# Lattice sampling never yields STFT phase retrieval

For every window `g ∈ L²(ℝ)`, spectrogram samples on a shifted lattice in the time-frequency
plane do not determine all square-integrable signals up to a global phase. The counterexamples
are first built for samples on equally spaced horizontal lines, from the reflected window and
its translate; a chirp then transfers them to an arbitrary shifted lattice, which lies on sheared
lines of this kind.
-/

open MeasureTheory
open scoped Pointwise InnerProductSpace FourierTransform ComplexConjugate

namespace PhaseRetrieval.InnerProductMeasurements

private lemma exists_ne_zero : ∃ f : ℝ →₂[volume] ℂ, f ≠ 0 := by
  refine ⟨indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℂ), ?_⟩
  rw [← norm_ne_zero_iff, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp

private lemma norm_add_I_mul_eq_norm_sub_I_mul {e a c : ℂ} (he : ‖e‖ = 1)
    (ha : conj (e * a) = e * a) (hc : conj (e * c) = e * c) :
    ‖a + Complex.I * c‖ = ‖a - Complex.I * c‖ := by
  have hconj : conj (e * a + Complex.I * (e * c)) = e * a - Complex.I * (e * c) := by
    rw [map_add, ha, map_mul, Complex.conj_I, hc]
    ring
  calc ‖a + Complex.I * c‖ = ‖e * a + Complex.I * (e * c)‖ := by
        rw [show e * a + Complex.I * (e * c) = e * (a + Complex.I * c) by ring, norm_mul, he,
          one_mul]
    _ = ‖e * a - Complex.I * (e * c)‖ := by rw [← hconj, Complex.norm_conj]
    _ = ‖a - Complex.I * c‖ := by
        rw [show e * a - Complex.I * (e * c) = e * (a - Complex.I * c) by ring, norm_mul, he,
          one_mul]

private lemma conj_fourierChar_neg_int_div_two (k : ℤ) :
    conj (𝐞 (-((k : ℝ) / 2)) : ℂ) = 𝐞 (-((k : ℝ) / 2)) := by
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg, Real.fourierChar_apply,
    Real.fourierChar_apply, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

private lemma norm_stft_add_eq_norm_stft_sub (g : ℝ →₂[volume] ℂ) {s : ℝ} (hs : s ≠ 0) (x : ℝ)
    (k : ℤ) :
    ‖stft g ((reflectionₗᵢ g + Complex.I • timeFrequencyShiftₗᵢ (s, 0) (reflectionₗᵢ g) :
        ℝ →₂[volume] ℂ)) (x, k / s)‖ =
      ‖stft g ((reflectionₗᵢ g - Complex.I • timeFrequencyShiftₗᵢ (s, 0) (reflectionₗᵢ g) :
        ℝ →₂[volume] ℂ)) (x, k / s)‖ := by
  set h := reflectionₗᵢ g
  set u := timeFrequencyShiftₗᵢ (s, 0) h
  rw [stft_eq_inner, stft_eq_inner, inner_add_right, inner_sub_right, inner_smul_right,
    ← stft_eq_inner, ← stft_eq_inner]
  refine norm_add_I_mul_eq_norm_sub_I_mul (e := 𝐞 (⟪x, (k : ℝ) / s⟫_ℝ / 2)) (Circle.norm_coe _)
    (by simpa [Circle.smul_def] using conj_fourierChar_smul_stft_reflectionₗᵢ g (x, k / s)) ?_
  have hsk : ⟪s, (k : ℝ) / s⟫_ℝ = k := by
    rw [RCLike.inner_apply, conj_trivial]
    field_simp
  have hu : stft g u (x, k / s) = 𝐞 (-⟪s, (k : ℝ) / s⟫_ℝ) • stft g h (x - s, k / s) := by
    rw [stft_timeFrequencyShiftₗᵢ, Prod.mk_sub_mk, sub_zero]
  have hphase : (𝐞 (⟪x, (k : ℝ) / s⟫_ℝ / 2) : ℂ) * 𝐞 (-⟪s, (k : ℝ) / s⟫_ℝ) =
      𝐞 (-((k : ℝ) / 2)) * 𝐞 (⟪x - s, (k : ℝ) / s⟫_ℝ / 2) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    rw [inner_sub_left, hsk]
    ring
  rw [hu, Circle.smul_def, smul_eq_mul, ← mul_assoc, hphase, mul_assoc, map_mul,
    conj_fourierChar_neg_int_div_two]
  congr 1
  simpa [Circle.smul_def] using conj_fourierChar_smul_stft_reflectionₗᵢ g (x - s, k / s)

private lemma false_of_window_eq_zero {S : Set (ℝ × ℝ)}
    (H : ∀ f h : ℝ →₂[volume] ℂ, (∀ z ∈ S, ‖stft (0 : ℝ →₂[volume] ℂ) f z‖ =
      ‖stft (0 : ℝ →₂[volume] ℂ) h z‖) → phase_equivalent (𝕜 := ℂ) f h) : False := by
  obtain ⟨f, hf⟩ := exists_ne_zero
  have hzero (F : ℝ →₂[volume] ℂ) (z : ℝ × ℝ) : stft (0 : ℝ →₂[volume] ℂ) F z = 0 := by
    rw [stft_eq_inner, map_zero, inner_zero_left]
  obtain ⟨α, -, hα⟩ := H f 0 fun z _ ↦ by rw [hzero, hzero]
  exact hf (by rw [hα, smul_zero])

private lemma not_phase_equivalent_add_sub {h : ℝ →₂[volume] ℂ} (hh : h ≠ 0) {s : ℝ} (hs : s ≠ 0)
    (ω₀ : ℝ) :
    ¬ phase_equivalent (𝕜 := ℂ)
      (timeFrequencyShiftₗᵢ (0, ω₀) (h + Complex.I • timeFrequencyShiftₗᵢ (s, 0) h))
      (timeFrequencyShiftₗᵢ (0, ω₀) (h - Complex.I • timeFrequencyShiftₗᵢ (s, 0) h)) := by
  rintro ⟨α, -, hα⟩
  rw [← map_smul (timeFrequencyShiftₗᵢ (0, ω₀)) α] at hα
  have heq := (timeFrequencyShiftₗᵢ (0, ω₀)).injective hα
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp
    (linearIndependent_timeFrequencyShiftₗᵢ hh (z := (s, 0)) hs) (1 - α)
    (Complex.I * (1 + α)) (by linear_combination (norm := module) heq)
  rw [sub_eq_zero] at h1
  rw [← h1] at h2
  norm_num at h2

/-- Spectrogram samples on equally spaced horizontal lines `ω ∈ ω₀ + (1 / s) ℤ` never determine
square-integrable signals up to a global phase, whatever the window. -/
theorem not_does_phase_retrieval_gaborSystem_of_subset_lines (g : ℝ →₂[volume] ℂ)
    {S : Set (ℝ × ℝ)} {ω₀ s : ℝ} (hs : 0 < s) (hS : ∀ z ∈ S, ∃ k : ℤ, z.2 = ω₀ + k / s) :
    ¬ does_phase_retrieval (𝕜 := ℂ) (gaborSystem g S) := by
  rw [does_phase_retrieval_gaborSystem_iff_norm_stft]
  intro H
  by_cases hg : g = 0
  · subst hg
    exact false_of_window_eq_zero H
  have hh : reflectionₗᵢ g ≠ 0 := by
    rwa [← norm_ne_zero_iff, LinearIsometry.norm_map, norm_ne_zero_iff]
  have hmod (F : ℝ →₂[volume] ℂ) (z : ℝ × ℝ) :
      stft g (timeFrequencyShiftₗᵢ (0, ω₀) F) z = stft g F (z.1, z.2 - ω₀) := by
    rw [stft_timeFrequencyShiftₗᵢ, show z - ((0 : ℝ), ω₀) = (z.1, z.2 - ω₀) from
      Prod.ext (sub_zero _) rfl]
    simp
  refine not_phase_equivalent_add_sub hh hs.ne' ω₀ (H _ _ fun z hz ↦ ?_)
  obtain ⟨k, hk⟩ := hS z hz
  rw [hmod, hmod, hk, add_sub_cancel_left]
  exact norm_stft_add_eq_norm_stft_sub g hs.ne' z.1 k

/-- Spectrogram samples on a shifted lattice never determine square-integrable signals up to a
global phase, whatever the window. -/
theorem not_does_phase_retrieval_gaborSystem_lattice (g : ℝ →₂[volume] ℂ)
    (Λ : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z₀ : ℝ × ℝ) :
    ¬ does_phase_retrieval (𝕜 := ℂ) (gaborSystem g (z₀ +ᵥ (Λ : Set (ℝ × ℝ)))) := by
  obtain ⟨c, ω₀, s, hs, hΛ⟩ := exists_parallel_lines_of_isZLattice Λ z₀
  rw [← (chirpₗᵢ c).apply_symm_apply g, does_phase_retrieval_gaborSystem_chirpₗᵢ_iff]
  refine not_does_phase_retrieval_gaborSystem_of_subset_lines _ (ω₀ := ω₀) hs ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨k, hk⟩ := hΛ z hz
  exact ⟨k, by simpa [smul_eq_mul] using hk⟩

end PhaseRetrieval.InnerProductMeasurements
