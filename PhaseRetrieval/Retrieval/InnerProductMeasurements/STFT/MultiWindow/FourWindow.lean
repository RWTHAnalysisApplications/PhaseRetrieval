/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.InnerProductMeasurements.STFT.Basic
import PhaseRetrieval.Retrieval.InnerProductMeasurements.ComplexTwoDim
import PhaseRetrieval.TimeFrequency.STFT.Bargmann
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Four-window phase retrieval with Hermite windows

If the coefficient vectors `(λ, μ) ∈ ℂ²` of windows `λ h₀ + μ h₁` do phase retrieval in `ℂ²`, then
the spectrogram samples with these windows on any set `S ⊆ ℝ²` whose points `x - i ω` form a set
of uniqueness for the Fock space `F²_{2π}` determine every signal in `L²(ℝ)` up to a global phase;
this holds for sets of lower density greater than `2`. In particular, the four windows `h₀` and
`βₖ h₀ + h₁`, `k = 1, 2, 3`, with non-collinear `β₁, β₂, β₃ ∈ ℂ` do phase retrieval on every
lattice of covolume at most `1 / 2`. For real-valued signals it suffices that `S` together with its
reflection `(x, ω) ↦ (x, -ω)` has this property; in particular, the shifted rectangular lattice
`(0, b / 4) + aℤ × bℤ` suffices whenever `a b ≤ 1`.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Real Pointwise

namespace PhaseRetrieval.InnerProductMeasurements

/-- At a sample point, equal spectrogram values for all windows determine the pair of short-time
Fourier transforms with windows `h₀` and `h₁` up to a common unimodular factor. -/
private lemma exists_stft_eq_mul {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)}
    (hP : does_phase_retrieval (𝕜 := ℂ) P) {f h : ℝ →₂[volume] ℂ} {w : ℝ × ℝ}
    (hw : ∀ i, ‖stft (hermiteCombination (P i)) f w‖ = ‖stft (hermiteCombination (P i)) h w‖) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ stft hermite₀ f w = τ * stft hermite₀ h w ∧
      stft hermite₁ f w = τ * stft hermite₁ h w := by
  have key (u : ℝ →₂[volume] ℂ) (i : ι) :
      ‖⟪(!₂[stft hermite₀ u w, stft hermite₁ u w] : EuclideanSpace ℂ (Fin 2)), P i⟫_ℂ‖ =
        ‖stft (hermiteCombination (P i)) u w‖ := by
    rw [norm_inner_symm, inner_euclideanSpace_fin_two, stft_hermiteCombination]
    simp
  obtain ⟨τ, hτ, heq⟩ := (does_phase_retrieval_iff_pointwise P).mp hP
    !₂[stft hermite₀ f w, stft hermite₁ f w] !₂[stft hermite₀ h w, stft hermite₁ h w]
    fun i ↦ by rw [key f i, key h i]; exact hw i
  have h₀ := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) heq
  have h₁ := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) heq
  simp only [PiLp.smul_apply, smul_eq_mul] at h₀ h₁
  exact ⟨τ, hτ, by simpa using h₀, by simpa using h₁⟩

private lemma lowerDensity_image_conj (A : Set ℂ) : lowerDensity (conj '' A) = lowerDensity A := by
  unfold lowerDensity
  congr 1
  funext r
  have hset : conj '' A ∩ Metric.closedBall 0 r = conj '' (A ∩ Metric.closedBall 0 r) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hr⟩
      exact ⟨a, ⟨ha, by simpa using hr⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hr⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, by simpa using hr⟩
  rw [hset, (starRingEnd ℂ).injective.encard_image]

/-- At a sample point `w`, equal spectrogram values for all windows determine the Bargmann
transform and its derivative at `w.1 - i w.2` up to a common unimodular factor. -/
private lemma exists_bargmann_eq_mul {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)}
    (hP : does_phase_retrieval (𝕜 := ℂ) P) {f h : ℝ →₂[volume] ℂ} {w : ℝ × ℝ}
    (hw : ∀ i, ‖stft (hermiteCombination (P i)) f w‖ = ‖stft (hermiteCombination (P i)) h w‖) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ bargmann f ⟨w.1, -w.2⟩ = τ * bargmann h ⟨w.1, -w.2⟩ ∧
      deriv (bargmann f) ⟨w.1, -w.2⟩ = τ * deriv (bargmann h) ⟨w.1, -w.2⟩ := by
  obtain ⟨τ, hτ, h₀, h₁⟩ := exists_stft_eq_mul hP hw
  have hF := bargmann_eq_stft_hermite₀ f ⟨w.1, -w.2⟩
  have hH := bargmann_eq_stft_hermite₀ h ⟨w.1, -w.2⟩
  have hdF := fockDeriv_bargmann_eq_stft_hermite₁ f ⟨w.1, -w.2⟩
  have hdH := fockDeriv_bargmann_eq_stft_hermite₁ h ⟨w.1, -w.2⟩
  simp only [fockDeriv, neg_neg, Prod.mk.eta] at hF hH hdF hdH
  have hFH : bargmann f ⟨w.1, -w.2⟩ = τ * bargmann h ⟨w.1, -w.2⟩ := by
    rw [hF, hH, h₀]
    ring
  have hD : deriv (bargmann f) ⟨w.1, -w.2⟩ - π * conj (⟨w.1, -w.2⟩ : ℂ) * bargmann f ⟨w.1, -w.2⟩ =
      τ * (deriv (bargmann h) ⟨w.1, -w.2⟩ - π * conj (⟨w.1, -w.2⟩ : ℂ) *
        bargmann h ⟨w.1, -w.2⟩) := by
    rw [hdF, hdH, h₁]
    ring
  exact ⟨τ, hτ, hFH, by linear_combination hD + π * conj (⟨w.1, -w.2⟩ : ℂ) * hFH⟩

/-- If the Bargmann transforms of `f` and `h` and their derivatives agree up to a common unimodular
factor at every point of a set of uniqueness for `F²_{2π}`, then `f` and `h` are phase
equivalent. -/
private lemma phase_equivalent_of_bargmann_eq_mul {f h : ℝ →₂[volume] ℂ} {Z : Set ℂ}
    (hZ : is_uniqueness_set (fockSpace (2 * π) : Set (ℂ → ℂ)) Z) (hloc : ∀ z ∈ Z, ∃ τ : ℂ,
      ‖τ‖ = 1 ∧ bargmann f z = τ * bargmann h z ∧ deriv (bargmann f) z = τ * deriv (bargmann h) z) :
    phase_equivalent (𝕜 := ℂ) f h := by
  have hle : fockSpace π ≤ fockSpace (2 * π) := by
    simpa only [polyanalyticFockSpace_one] using polyanalyticFockSpace_mono (n := 1) (m := 1)
      le_rfl Real.pi_pos (by linarith [Real.pi_pos] : π ≤ 2 * π)
  have hmem (u : ℝ →₂[volume] ℂ) : bargmann u ∈ fockSpace (2 * π) :=
    hle (bargmann_mem_fockSpace u)
  -- The Wronskian of the two Bargmann transforms vanishes on `Z`, hence everywhere.
  have hW := hZ _ (wronskian_bargmann_mem_fockSpace f h) fun z hz ↦ by
    obtain ⟨τ, -, h₀, h₁⟩ := hloc z hz
    simp only [wronskian, Pi.zero_apply, h₀, h₁]
    ring
  by_cases hF₀ : bargmann f = 0
  · have hH₀ := hZ _ (hmem h) fun z hz ↦ by
      obtain ⟨τ, hτ, h₀, -⟩ := hloc z hz
      rw [congrFun hF₀ z, Pi.zero_apply, eq_comm, mul_eq_zero] at h₀
      exact h₀.resolve_left (by rintro rfl; simp at hτ)
    have hfh' : h = f := bargmann_injective (show bargmann h = bargmann f by rw [hH₀, hF₀])
    exact ⟨1, norm_one, by rw [hfh', one_smul]⟩
  obtain ⟨c, hc⟩ := exists_eq_mul_of_wronskian_eq_zero (differentiable_bargmann f)
    (differentiable_bargmann h) hF₀ hW
  have hc₁ : ‖c‖ = 1 := by
    by_contra hne
    refine hF₀ (hZ _ (hmem f) fun z hz ↦ ?_)
    obtain ⟨τ, hτ, h₀, -⟩ := hloc z hz
    rw [hc z] at h₀
    have hτc : τ * c ≠ 1 := fun h₁ ↦ hne (by simpa [hτ] using congrArg norm h₁)
    have : (1 - τ * c) * bargmann f z = 0 := by linear_combination h₀
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hτc.symm)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    simp at hc₁
  have hhf : h = c • f := bargmann_injective (show bargmann h = bargmann ⇑(c • f) by
    rw [bargmann_smul]
    funext z
    exact hc z)
  refine ⟨c⁻¹, by rw [norm_inv, hc₁, inv_one], ?_⟩
  rw [hhf, smul_smul, inv_mul_cancel₀ hc₀, one_smul]

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on every sampling set `S ⊆ ℝ²` whose points `x - i ω` form a set of uniqueness
for `F²_{2π}`. -/
theorem does_phase_retrieval_multiGaborSystem_hermiteCombination_of_is_uniqueness_set
    {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    {S : Set (ℝ × ℝ)}
    (hS : is_uniqueness_set (fockSpace (2 * π) : Set (ℂ → ℂ)) {z : ℂ | (z.re, -z.im) ∈ S}) :
    does_phase_retrieval (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i)) S) := by
  rw [does_phase_retrieval_multiGaborSystem_iff_norm_stft]
  intro f h hfh
  -- The sample point `(x, ω)` corresponds to the point `x - i ω` of the Bargmann transforms.
  refine phase_equivalent_of_bargmann_eq_mul hS fun z hz ↦ ?_
  simpa using exists_bargmann_eq_mul hP fun i ↦ hfh i _ hz

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on every sampling set `S ⊆ ℝ²` of lower density greater than `2`, where `ℝ²` is
identified with `ℂ`. -/
theorem does_phase_retrieval_multiGaborSystem_hermiteCombination_of_lt_lowerDensity
    {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    {S : Set (ℝ × ℝ)} (hS : 2 < lowerDensity (Complex.equivRealProd.symm '' S)) :
    does_phase_retrieval (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i)) S) := by
  refine does_phase_retrieval_multiGaborSystem_hermiteCombination_of_is_uniqueness_set hP
    (is_uniqueness_set_fockSpace_of_lt_lowerDensity (by positivity) ?_)
  have hset : {z : ℂ | (z.re, -z.im) ∈ S} = conj '' (Complex.equivRealProd.symm '' S) := by
    rw [Set.image_eq_preimage_of_inverse (f := conj) (g := conj) Complex.conj_conj
      Complex.conj_conj, Equiv.image_symm_eq_preimage]
    rfl
  rw [hset, lowerDensity_image_conj, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  simpa using hS

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on every lattice of covolume at most `1 / 2`. -/
theorem does_phase_retrieval_multiGaborSystem_hermiteCombination_zlattice {ι : Type*}
    {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    (Λ : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hcovol : ZLattice.covolume Λ ≤ 1 / 2) :
    does_phase_retrieval (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i)) Λ) := by
  -- The lattice of points `x - i ω` with `(x, ω) ∈ Λ`.
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))
  set Γ := ZLattice.comap ℝ Λ e.toLinearMap
  have he : MeasurePreserving e :=
    ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
      Complex.volume_preserving_equiv_real_prod
  have hset : (0 : ℂ) +ᵥ (Γ : Set ℂ) = {z : ℂ | (z.re, -z.im) ∈ Λ} := by
    rw [zero_vadd, ZLattice.coe_comap]
    rfl
  refine does_phase_retrieval_multiGaborSystem_hermiteCombination_of_is_uniqueness_set hP
    (hset ▸ is_uniqueness_set_fockSpace_vadd_zlattice (by positivity) Γ ?_ 0)
  rwa [ZLattice.covolume_comap Λ volume volume he, show π / (2 * π) = 1 / 2 by field_simp]

/-- The four windows `h₀` and `βₖ h₀ + h₁`, `k = 1, 2, 3`, do phase retrieval on every lattice of
covolume at most `1 / 2` if the points `β₁, β₂, β₃` of the complex plane are not collinear. -/
theorem does_phase_retrieval_multiGaborSystem_zlattice_of_not_collinear {β : Fin 3 → ℂ}
    (hβ : ¬Collinear ℝ (Set.range β)) (Λ : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hcovol : ZLattice.covolume Λ ≤ 1 / 2) :
    does_phase_retrieval (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination
      ((Fin.cons !₂[1, 0] fun k ↦ !₂[β k, 1] : Fin 4 → EuclideanSpace ℂ (Fin 2)) i)) Λ) :=
  does_phase_retrieval_multiGaborSystem_hermiteCombination_zlattice
    (does_phase_retrieval_cons_iff_not_collinear.mpr hβ) Λ hcovol

private lemma bargmann_conj_of_im_eq_zero {f : ℝ →₂[volume] ℂ} (hf : ∀ᵐ t ∂volume, (f t).im = 0)
    (z : ℂ) : bargmann f (conj z) = conj (bargmann f z) := by
  rw [← bargmann_conj]
  unfold bargmann
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf] with t ht
  rw [Complex.conj_eq_iff_im.mpr ht]

private lemma deriv_bargmann_conj_of_im_eq_zero {f : ℝ →₂[volume] ℂ}
    (hf : ∀ᵐ t ∂volume, (f t).im = 0) (z : ℂ) :
    deriv (bargmann f) (conj z) = conj (deriv (bargmann f) z) := by
  have hsymm : conj ∘ bargmann f ∘ conj = bargmann f := by
    funext u
    simp [bargmann_conj_of_im_eq_zero hf]
  have := HasDerivAt.conj_conj (differentiable_bargmann f z).hasDerivAt
  rw [hsymm] at this
  exact this.deriv

/-- A set together with its reflection `(x, ω) ↦ (x, -ω)` gives the same points `x + i ω` and
`x - i ω`. -/
private lemma setOf_mem_union_reflection (S : Set (ℝ × ℝ)) :
    {z : ℂ | (z.re, -z.im) ∈ S ∪ (fun w ↦ (w.1, -w.2)) '' S} =
      Complex.equivRealProd.symm '' (S ∪ (fun w ↦ (w.1, -w.2)) '' S) := by
  rw [Equiv.image_symm_eq_preimage, Set.image_eq_preimage_of_inverse
    (f := fun w : ℝ × ℝ ↦ (w.1, -w.2)) (g := fun w ↦ (w.1, -w.2)) (fun _ ↦ by simp)
    (fun _ ↦ by simp)]
  ext z
  simp [or_comm]

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on real-valued signals on every `S ⊆ ℝ²` whose union with its reflection
`(x, ω) ↦ (x, -ω)` forms, as points `x - i ω`, a set of uniqueness for `F²_{2π}`. -/
theorem does_phase_retrieval_on_multiGaborSystem_hermiteCombination_of_is_uniqueness_set
    {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    {S : Set (ℝ × ℝ)}
    (hS : is_uniqueness_set (fockSpace (2 * π) : Set (ℂ → ℂ))
      {z : ℂ | (z.re, -z.im) ∈ S ∪ (fun w ↦ (w.1, -w.2)) '' S}) :
    does_phase_retrieval_on (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i)) S)
      {f | ∀ᵐ t ∂volume, (f t).im = 0} := by
  rw [does_phase_retrieval_on_iff_pointwise]
  intro f hf h hh hfh
  have hloc (z : ℂ) (hz : (z.re, -z.im) ∈ S) : ∃ τ : ℂ, ‖τ‖ = 1 ∧
      bargmann f z = τ * bargmann h z ∧ deriv (bargmann f) z = τ * deriv (bargmann h) z := by
    have hw (i : ι) : ‖stft (hermiteCombination (P i)) f (z.re, -z.im)‖ =
        ‖stft (hermiteCombination (P i)) h (z.re, -z.im)‖ := by
      have := hfh (i, ⟨(z.re, -z.im), hz⟩)
      rwa [norm_inner_symm, multiGaborSystem, ← stft_eq_inner, norm_inner_symm,
        ← stft_eq_inner] at this
    simpa using exists_bargmann_eq_mul hP hw
  -- For real-valued signals the Bargmann transforms are symmetric under conjugation.
  refine phase_equivalent_of_bargmann_eq_mul hS ?_
  rintro z (hz | ⟨w, hw, hwz⟩)
  · exact hloc z hz
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp hwz
  have hz' : w = ((conj z).re, -(conj z).im) :=
    Prod.ext (by simpa using h₁) (by simpa using h₂)
  obtain ⟨τ, hτ, h₀, h₁⟩ := hloc _ (hz' ▸ hw)
  refine ⟨conj τ, by rwa [RCLike.norm_conj], ?_, ?_⟩
  · rw [← Complex.conj_conj z, bargmann_conj_of_im_eq_zero hf, bargmann_conj_of_im_eq_zero hh, h₀,
      map_mul]
  · rw [← Complex.conj_conj z, deriv_bargmann_conj_of_im_eq_zero hf,
      deriv_bargmann_conj_of_im_eq_zero hh, h₁, map_mul]

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on real-valued signals on every `S ⊆ ℝ²` whose union with its reflection
`(x, ω) ↦ (x, -ω)` has lower density greater than `2`, where `ℝ²` is identified with `ℂ`. -/
theorem does_phase_retrieval_on_multiGaborSystem_hermiteCombination_of_lt_lowerDensity
    {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    {S : Set (ℝ × ℝ)}
    (hS : 2 < lowerDensity (Complex.equivRealProd.symm '' (S ∪ (fun w ↦ (w.1, -w.2)) '' S))) :
    does_phase_retrieval_on (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i)) S)
      {f | ∀ᵐ t ∂volume, (f t).im = 0} := by
  refine does_phase_retrieval_on_multiGaborSystem_hermiteCombination_of_is_uniqueness_set hP
    (is_uniqueness_set_fockSpace_of_lt_lowerDensity (by positivity) ?_)
  rw [setOf_mem_union_reflection, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  simpa using hS

private noncomputable def rectangularBasis {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).isUnitSMul (w := ![a, c]) fun i ↦ by fin_cases i <;> simp [ha, hc]

private lemma covolume_rectangularBasis {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (rectangularBasis ha hc))) = |a * c| := by
  set B := rectangularBasis ha hc
  have h (i : Fin 2) : ((B.restrictScalars ℤ i : Submodule.span ℤ (Set.range B)) : Fin 2 → ℝ) =
      B i := B.restrictScalars_apply ℤ i
  rw [ZLattice.covolume_eq_det _ (B.restrictScalars ℤ)]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Function.comp_apply, h]
  simp [B, rectangularBasis, Module.Basis.isUnitSMul_apply, abs_mul]

private lemma mem_span_rectangularBasis_iff {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (x : Fin 2 → ℝ) :
    x ∈ Submodule.span ℤ (Set.range (rectangularBasis ha hc)) ↔
      (∃ m : ℤ, x 0 = m * a) ∧ ∃ k : ℤ, x 1 = k * c := by
  have hB (d : Fin 2 → ℤ) : ∑ i, d i • rectangularBasis ha hc i = ![d 0 * a, d 1 * c] := by
    ext i
    fin_cases i <;> simp [rectangularBasis, Module.Basis.isUnitSMul_apply, mul_comm]
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [hB]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨⟨d 0, rfl⟩, ⟨d 1, rfl⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    refine ⟨![m, k], ?_⟩
    ext i
    fin_cases i <;> simp [hm, hk]

private lemma mem_image_shifted_rectangular_iff {a b : ℝ} (z : ℂ) :
    z ∈ Complex.equivRealProd.symm '' ({w : ℝ × ℝ | ∃ m n : ℤ, w = (m * a, n * b + b / 4)} ∪
      (fun w ↦ (w.1, -w.2)) '' {w | ∃ m n : ℤ, w = (m * a, n * b + b / 4)}) ↔
      (∃ m : ℤ, z.re = m * a) ∧ ∃ k : ℤ, z.im - b / 4 = k * (b / 2) := by
  rw [Equiv.image_symm_eq_preimage, Set.mem_preimage, Complex.equivRealProd_apply,
    Set.image_eq_preimage_of_inverse (f := fun w : ℝ × ℝ ↦ (w.1, -w.2))
      (g := fun w ↦ (w.1, -w.2)) (fun _ ↦ by simp) (fun _ ↦ by simp)]
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨m, n, hm, hn⟩ | ⟨m, n, hm, hn⟩)
    · exact ⟨⟨m, hm⟩, ⟨2 * n, by rw [hn]; push_cast; ring⟩⟩
    · exact ⟨⟨m, hm⟩, ⟨-2 * n - 1, by push_cast; linear_combination (-1 : ℝ) * hn⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' k
    · exact Or.inl ⟨m, n, hm, by push_cast at hk; linarith⟩
    · exact Or.inr ⟨m, -n - 1, hm, by push_cast at hk ⊢; linarith⟩

private lemma is_uniqueness_set_image_shifted_rectangular {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ≤ 1) :
    is_uniqueness_set (fockSpace (2 * π) : Set (ℂ → ℂ))
      (Complex.equivRealProd.symm '' ({w : ℝ × ℝ | ∃ m n : ℤ, w = (m * a, n * b + b / 4)} ∪
        (fun w ↦ (w.1, -w.2)) '' {w | ∃ m n : ℤ, w = (m * a, n * b + b / 4)})) := by
  have hb₂ : b / 2 ≠ 0 := by positivity
  set L := Submodule.span ℤ (Set.range (rectangularBasis ha.ne' hb₂))
  set e : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFun.toContinuousLinearEquiv
  set Γ := ZLattice.comap ℝ L e.toLinearMap
  have hset : Complex.equivRealProd.symm '' ({w : ℝ × ℝ | ∃ m n : ℤ,
      w = (m * a, n * b + b / 4)} ∪ (fun w ↦ (w.1, -w.2)) '' {w | ∃ m n : ℤ,
        w = (m * a, n * b + b / 4)}) = (⟨0, b / 4⟩ : ℂ) +ᵥ (Γ : Set ℂ) := by
    ext z
    have he : e (-(⟨0, b / 4⟩ : ℂ) +ᵥ z) = ![z.re, z.im - b / 4] := by
      ext i
      fin_cases i <;> simp [e, sub_eq_neg_add]
    rw [mem_image_shifted_rectangular_iff, Set.mem_vadd_set_iff_neg_vadd_mem, ZLattice.coe_comap,
      Set.mem_preimage, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, he,
      SetLike.mem_coe, mem_span_rectangularBasis_iff]
    rfl
  have hcov : ZLattice.covolume Γ = a * b / 2 := by
    rw [ZLattice.covolume_comap L volume volume (e := e) Complex.volume_preserving_equiv_pi,
      covolume_rectangularBasis, abs_of_pos (by positivity)]
    ring
  rw [hset]
  refine is_uniqueness_set_fockSpace_vadd_zlattice (by positivity) Γ ?_ _
  rw [hcov, show π / (2 * π) = 1 / 2 by field_simp]
  linarith

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on real-valued signals on the shifted lattice `(0, b / 4) + aℤ × bℤ` if
`a b ≤ 1`. -/
theorem does_phase_retrieval_on_multiGaborSystem_hermiteCombination_shifted_rectangular
    {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b ≤ 1) :
    does_phase_retrieval_on (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i))
      {w | ∃ m n : ℤ, w = (m * a, n * b + b / 4)}) {f | ∀ᵐ t ∂volume, (f t).im = 0} := by
  refine does_phase_retrieval_on_multiGaborSystem_hermiteCombination_of_is_uniqueness_set hP ?_
  rw [setOf_mem_union_reflection]
  exact is_uniqueness_set_image_shifted_rectangular ha hb hab

/-- The four windows `h₀` and `βₖ h₀ + h₁`, `k = 1, 2, 3`, do phase retrieval on real-valued
signals on the shifted lattice `(0, b / 4) + aℤ × bℤ` if `a b ≤ 1` and the points `β₁, β₂, β₃` of
the complex plane are not collinear. -/
theorem does_phase_retrieval_on_multiGaborSystem_shifted_rectangular_of_not_collinear
    {β : Fin 3 → ℂ} (hβ : ¬Collinear ℝ (Set.range β)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b ≤ 1) :
    does_phase_retrieval_on (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination
      ((Fin.cons !₂[1, 0] fun k ↦ !₂[β k, 1] : Fin 4 → EuclideanSpace ℂ (Fin 2)) i))
      {w | ∃ m n : ℤ, w = (m * a, n * b + b / 4)}) {f | ∀ᵐ t ∂volume, (f t).im = 0} :=
  does_phase_retrieval_on_multiGaborSystem_hermiteCombination_shifted_rectangular
    (does_phase_retrieval_cons_iff_not_collinear.mpr hβ) ha hb hab

end PhaseRetrieval.InnerProductMeasurements
