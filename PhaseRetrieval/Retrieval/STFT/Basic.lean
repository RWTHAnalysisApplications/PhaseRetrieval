/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.Frames.Discrete.Basic
import PhaseRetrieval.TimeFrequency.STFT.L2

/-!
# Phase retrieval from short-time Fourier transform samples

Sampling the spectrogram `|V_g f|` on a set `S` of the time-frequency plane is phase retrieval
with the Gabor system `(π(z) g)_{z ∈ S}` in `L²`. We define this family, so that the existing
notion `does_phase_retrieval` applies, and characterize it by equality of spectrogram samples.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- The Gabor system of a window `g ∈ L²` on a set `S` of the time-frequency plane: the family
of time-frequency shifts `π(z) g`, `z ∈ S`. -/
noncomputable def gaborSystem (g : V →₂[volume] ℂ) (S : Set (V × V)) : S → (V →₂[volume] ℂ) :=
  fun z ↦ timeFrequencyShiftₗᵢ z g

/-- Phase-equivalent signals have the same spectrogram. -/
theorem norm_stft_eq_of_phase_equivalent (g : V →₂[volume] ℂ) {f h : V →₂[volume] ℂ}
    (hfh : phase_equivalent (𝕜 := ℂ) f h) (z : V × V) :
    ‖stft g f z‖ = ‖stft g h z‖ := by
  obtain ⟨α, hα, rfl⟩ := hfh
  rw [stft_congr_ae (Filter.EventuallyEq.refl _ _) (Lp.coeFn_smul α h) z, stft_smul_right,
    norm_mul, hα, one_mul]

/-- A Gabor system does phase retrieval if and only if equal spectrogram samples on `S` determine
the signal up to a global phase. -/
theorem does_phase_retrieval_gaborSystem_iff_norm_stft (g : V →₂[volume] ℂ) (S : Set (V × V)) :
    does_phase_retrieval (𝕜 := ℂ) (gaborSystem g S) ↔
      ∀ f h : V →₂[volume] ℂ, (∀ z ∈ S, ‖stft g f z‖ = ‖stft g h z‖) →
        phase_equivalent (𝕜 := ℂ) f h := by
  have key (f : V →₂[volume] ℂ) (z : S) : ‖⟪f, gaborSystem g S z⟫_ℂ‖ = ‖stft g f z‖ := by
    rw [norm_inner_symm, gaborSystem, ← stft_eq_inner]
  simp only [does_phase_retrieval_iff_pointwise, key, Subtype.forall]

end PhaseRetrieval
