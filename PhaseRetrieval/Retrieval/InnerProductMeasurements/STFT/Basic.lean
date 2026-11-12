/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Basic
import PhaseRetrieval.TimeFrequency.STFT.L2

/-!
# Phase retrieval from short-time Fourier transform samples

Sampling the spectrogram `|V_g f|` on a set `S` of the time-frequency plane is phase retrieval
with the Gabor system `(π(z) g)_{z ∈ S}` in `L²`. We define this family, so that the existing
notion `does_phase_retrieval` applies, and characterize it by equality of spectrogram samples.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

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

/-- The multi-window Gabor system of a family of windows `g i ∈ L²` on a set `S` of the
time-frequency plane: the family of time-frequency shifts `π(z) (g i)`, `i : ι`, `z ∈ S`. -/
noncomputable def multiGaborSystem {ι : Type*} (g : ι → V →₂[volume] ℂ) (S : Set (V × V)) :
    ι × S → (V →₂[volume] ℂ) :=
  fun x ↦ timeFrequencyShiftₗᵢ x.2 (g x.1)

/-- A multi-window Gabor system does phase retrieval if and only if equal spectrogram samples on
`S` for all windows determine the signal up to a global phase. -/
theorem does_phase_retrieval_multiGaborSystem_iff_norm_stft {ι : Type*}
    (g : ι → V →₂[volume] ℂ) (S : Set (V × V)) :
    does_phase_retrieval (𝕜 := ℂ) (multiGaborSystem g S) ↔
      ∀ f h : V →₂[volume] ℂ, (∀ i, ∀ z ∈ S, ‖stft (g i) f z‖ = ‖stft (g i) h z‖) →
        phase_equivalent (𝕜 := ℂ) f h := by
  have key (f : V →₂[volume] ℂ) (x : ι × S) :
      ‖⟪f, multiGaborSystem g S x⟫_ℂ‖ = ‖stft (g x.1) f x.2‖ := by
    rw [norm_inner_symm, multiGaborSystem, ← stft_eq_inner]
  simp only [does_phase_retrieval_iff_pointwise, key, Prod.forall, Subtype.forall]

private lemma phase_equivalent_linearIsometryEquiv_iff
    (e : (V →₂[volume] ℂ) ≃ₗᵢ[ℂ] (V →₂[volume] ℂ)) {f h : V →₂[volume] ℂ} :
    phase_equivalent (𝕜 := ℂ) (e f) (e h) ↔ phase_equivalent (𝕜 := ℂ) f h := by
  constructor
  · rintro ⟨α, hα, heq⟩
    exact ⟨α, hα, e.injective (by rw [heq, map_smul])⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α, hα, map_smul e α h⟩

/-- Phase retrieval with a Gabor system is invariant under shears: multiplying the window by the
chirp `c` and shearing the sampling set by `(x, ω) ↦ (x, ω - c x)` gives equivalent problems. -/
theorem does_phase_retrieval_gaborSystem_chirpₗᵢ_iff (c : ℝ) (g : V →₂[volume] ℂ)
    (S : Set (V × V)) :
    does_phase_retrieval (𝕜 := ℂ) (gaborSystem (chirpₗᵢ c g) S) ↔
      does_phase_retrieval (𝕜 := ℂ)
        (gaborSystem g ((fun z : V × V ↦ (z.1, z.2 - c • z.1)) '' S)) := by
  have key (f : V →₂[volume] ℂ) (z : V × V) :
      ‖stft (chirpₗᵢ c g) (chirpₗᵢ c f) z‖ = ‖stft g f (z.1, z.2 - c • z.1)‖ := by
    rw [stft_chirpₗᵢ, Circle.norm_smul]
  simp only [does_phase_retrieval_gaborSystem_iff_norm_stft, Set.forall_mem_image]
  constructor
  · intro H f h hfh
    rw [← phase_equivalent_linearIsometryEquiv_iff (chirpₗᵢ c)]
    exact H _ _ fun z hz ↦ by rw [key, key]; exact hfh hz
  · intro H f h hfh
    rw [← (chirpₗᵢ c).apply_symm_apply f, ← (chirpₗᵢ c).apply_symm_apply h,
      phase_equivalent_linearIsometryEquiv_iff]
    refine H _ _ fun z hz ↦ ?_
    rw [← key, ← key, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    exact hfh z hz

end PhaseRetrieval.InnerProductMeasurements
