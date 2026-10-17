/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.STFT.Basic
import PhaseRetrieval.Retrieval.Frames.Discrete.ComplexTwoDim
import PhaseRetrieval.TimeFrequency.STFT.Bargmann
import PhaseRetrieval.Analysis.Complex.UniquenessSets
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Four-window phase retrieval with Hermite windows

If the coefficient vectors `(λ, μ) ∈ ℂ²` of windows `λ h₀ + μ h₁` do phase retrieval in `ℂ²`, then
the spectrogram samples with these windows on any set `S ⊆ ℝ² ≅ ℂ` of lower density greater
than `2` determine every signal in `L²(ℝ)` up to a global phase. In particular, the four windows
`h₀` and `βₖ h₀ + h₁`, `k = 1, 2, 3`, with non-collinear `β₁, β₂, β₃ ∈ ℂ` do phase retrieval on
every lattice of covolume less than `1 / 2`. For real-valued signals it suffices that `S` together
with its reflection `(x, ω) ↦ (x, -ω)` has lower density greater than `2`; in particular, the
shifted rectangular lattice `(0, b / 4) + aℤ × bℤ` suffices whenever `a b < 1`.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Real Pointwise

namespace PhaseRetrieval

private lemma inner_eq (p v : EuclideanSpace ℂ (Fin 2)) :
    ⟪p, v⟫_ℂ = conj (p 0) * v 0 + conj (p 1) * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma stft_hermiteCombination (p : EuclideanSpace ℂ (Fin 2)) (f : ℝ →₂[volume] ℂ)
    (w : ℝ × ℝ) :
    stft (hermiteCombination p) f w =
      conj (p 0) * stft hermite₀ f w + conj (p 1) * stft hermite₁ f w := by
  have hae : ⇑(hermiteCombination p) =ᵐ[volume] p 0 • hermite₀ + p 1 • hermite₁ := by
    unfold hermiteCombination
    filter_upwards [Lp.coeFn_add (p 0 • (memLp_hermite₀ 2).toLp hermite₀)
      (p 1 • (memLp_hermite₁ 2).toLp hermite₁),
      Lp.coeFn_smul (p 0) ((memLp_hermite₀ 2).toLp hermite₀),
      Lp.coeFn_smul (p 1) ((memLp_hermite₁ 2).toLp hermite₁),
      (memLp_hermite₀ 2).coeFn_toLp, (memLp_hermite₁ 2).coeFn_toLp] with t h₁ h₂ h₃ h₄ h₅
    simp only [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, h₄, h₅]
  rw [stft_congr_ae hae (Filter.EventuallyEq.refl _ _), stft_add_left
    ((memLp_hermite₀ 2).const_smul _) ((memLp_hermite₁ 2).const_smul _) (Lp.memLp f),
    stft_smul_left, stft_smul_left]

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
    rw [norm_inner_symm, inner_eq, stft_hermiteCombination]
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

private lemma bargmann_mem_entireGaussianGrowth (f : ℝ →₂[volume] ℂ) :
    bargmann f ∈ entireGaussianGrowth π :=
  ⟨differentiable_bargmann f, ‖f‖, norm_bargmann_le f⟩

private lemma differentiable_deriv_bargmann (f : ℝ →₂[volume] ℂ) :
    Differentiable ℂ (deriv (bargmann f)) :=
  fun z ↦ ((differentiable_bargmann f).analyticAt z).deriv.differentiableAt

private lemma norm_bargmann_factor (z : ℂ) :
    ‖Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im)‖ =
      Real.exp (π / 2 * ‖z‖ ^ 2) := by
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  simp

/-- The Wronskian of two Bargmann transforms has Gaussian growth `exp (π |z|²)`. -/
private lemma wronskian_mem_entireGaussianGrowth (f h : ℝ →₂[volume] ℂ) :
    (fun z ↦ bargmann f z * deriv (bargmann h) z - deriv (bargmann f) z * bargmann h z) ∈
      entireGaussianGrowth (2 * π) := by
  set m := (eLpNorm hermite₁ 2 volume).toReal
  have hV₀ (u : ℝ →₂[volume] ℂ) (w : ℝ × ℝ) : ‖stft hermite₀ u w‖ ≤ ‖u‖ := by
    simpa [eLpNorm_hermite₀, Lp.norm_def] using
      norm_stft_le_eLpNorm_mul_eLpNorm (memLp_hermite₀ 2) (Lp.memLp u) w
  have hV₁ (u : ℝ →₂[volume] ℂ) (w : ℝ × ℝ) : ‖stft hermite₁ u w‖ ≤ ‖u‖ * m := by
    simpa [Lp.norm_def, m] using
      norm_stft_le_eLpNorm_mul_eLpNorm (memLp_hermite₁ 2) (Lp.memLp u) w
  refine ⟨((differentiable_bargmann f).mul (differentiable_deriv_bargmann h)).sub
    ((differentiable_deriv_bargmann f).mul (differentiable_bargmann h)),
    2 * (‖f‖ * ‖h‖ * m), fun z ↦ ?_⟩
  set E := Complex.exp (((π / 2 * ‖z‖ ^ 2 : ℝ) : ℂ) - π * Complex.I * z.re * z.im)
  set w : ℝ × ℝ := (z.re, -z.im)
  have hF := bargmann_eq_stft_hermite₀ f z
  have hH := bargmann_eq_stft_hermite₀ h z
  have hdF := deriv_bargmann_sub_mul_bargmann_eq_stft_hermite₁ f z
  have hdH := deriv_bargmann_sub_mul_bargmann_eq_stft_hermite₁ h z
  have hW : bargmann f z * deriv (bargmann h) z - deriv (bargmann f) z * bargmann h z =
      E * E * (stft hermite₀ f w * stft hermite₁ h w - stft hermite₁ f w * stft hermite₀ h w) := by
    rw [show deriv (bargmann h) z = E * stft hermite₁ h w + π * conj z * bargmann h z by
      linear_combination hdH, show deriv (bargmann f) z =
        E * stft hermite₁ f w + π * conj z * bargmann f z by linear_combination hdF, hF, hH]
    ring
  dsimp only
  rw [hW, norm_mul, norm_mul, norm_bargmann_factor]
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  calc Real.exp (π / 2 * ‖z‖ ^ 2) * Real.exp (π / 2 * ‖z‖ ^ 2) *
        ‖stft hermite₀ f w * stft hermite₁ h w - stft hermite₁ f w * stft hermite₀ h w‖
      ≤ Real.exp (π / 2 * ‖z‖ ^ 2) * Real.exp (π / 2 * ‖z‖ ^ 2) *
          (‖f‖ * (‖h‖ * m) + ‖f‖ * m * ‖h‖) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul (hV₀ f w) (hV₁ h w) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (hV₁ f w) (hV₀ h w) (norm_nonneg _) (by positivity))
    _ = 2 * (‖f‖ * ‖h‖ * m) * Real.exp (2 * π / 2 * ‖z‖ ^ 2) := by
        rw [← Real.exp_add]
        ring_nf

/-- Two entire functions with vanishing Wronskian are proportional. -/
private lemma exists_eq_mul_of_wronskian_eq_zero {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (hF₀ : F ≠ 0) (hW : ∀ z, F z * deriv G z - deriv F z * G z = 0) :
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
    linear_combination hW z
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

private lemma bargmann_coe_smul (c : ℂ) (f : ℝ →₂[volume] ℂ) :
    bargmann ⇑(c • f) = c • bargmann f := by
  funext z
  rw [bargmann_eq_stft_hermite₀ (c • f), stft_congr_ae (Filter.EventuallyEq.refl _ _)
    (Lp.coeFn_smul c f), stft_smul_right, Pi.smul_apply, bargmann_eq_stft_hermite₀ f, smul_eq_mul]
  ring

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
  have hdF := deriv_bargmann_sub_mul_bargmann_eq_stft_hermite₁ f ⟨w.1, -w.2⟩
  have hdH := deriv_bargmann_sub_mul_bargmann_eq_stft_hermite₁ h ⟨w.1, -w.2⟩
  simp only [neg_neg, Prod.mk.eta] at hF hH hdF hdH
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
factor at every point of a set of lower density greater than `2`, then `f` and `h` are phase
equivalent. -/
private lemma phase_equivalent_of_bargmann_eq_mul {f h : ℝ →₂[volume] ℂ} {Z : Set ℂ}
    (hZ : 2 < lowerDensity Z) (hloc : ∀ z ∈ Z, ∃ τ : ℂ, ‖τ‖ = 1 ∧
      bargmann f z = τ * bargmann h z ∧ deriv (bargmann f) z = τ * deriv (bargmann h) z) :
    phase_equivalent (𝕜 := ℂ) f h := by
  have hdens {α : ℝ} (hα : α ≤ 2 * π) : ENNReal.ofReal (α / π) < lowerDensity Z := by
    refine lt_of_le_of_lt ?_ hZ
    calc ENNReal.ofReal (α / π) ≤ ENNReal.ofReal 2 :=
          ENNReal.ofReal_le_ofReal ((div_le_iff₀ Real.pi_pos).mpr (by linarith))
      _ = 2 := by norm_num
  -- The Wronskian of the two Bargmann transforms vanishes on `Z`, hence everywhere.
  have hW := is_uniqueness_set_entireGaussianGrowth_of_lt_lowerDensity (hdens le_rfl) _
    (wronskian_mem_entireGaussianGrowth f h) fun z hz ↦ by
      obtain ⟨τ, -, h₀, h₁⟩ := hloc z hz
      simp only [Pi.zero_apply, h₀, h₁]
      ring
  have hπ : π ≤ 2 * π := by linarith [Real.pi_pos]
  by_cases hF₀ : bargmann f = 0
  · have hH₀ := is_uniqueness_set_entireGaussianGrowth_of_lt_lowerDensity (hdens hπ) _
      (bargmann_mem_entireGaussianGrowth h) fun z hz ↦ by
        obtain ⟨τ, hτ, h₀, -⟩ := hloc z hz
        rw [congrFun hF₀ z, Pi.zero_apply, eq_comm, mul_eq_zero] at h₀
        exact h₀.resolve_left (by rintro rfl; simp at hτ)
    have hfh' : h = f := bargmann_injective (show bargmann h = bargmann f by rw [hH₀, hF₀])
    exact ⟨1, norm_one, by rw [hfh', one_smul]⟩
  obtain ⟨c, hc⟩ := exists_eq_mul_of_wronskian_eq_zero (differentiable_bargmann f)
    (differentiable_bargmann h) hF₀ fun z ↦ congrFun hW z
  have hc₁ : ‖c‖ = 1 := by
    by_contra hne
    refine hF₀ (is_uniqueness_set_entireGaussianGrowth_of_lt_lowerDensity (hdens hπ) _
      (bargmann_mem_entireGaussianGrowth f) fun z hz ↦ ?_)
    obtain ⟨τ, hτ, h₀, -⟩ := hloc z hz
    rw [hc z] at h₀
    have hτc : τ * c ≠ 1 := fun h₁ ↦ hne (by simpa [hτ] using congrArg norm h₁)
    have : (1 - τ * c) * bargmann f z = 0 := by linear_combination h₀
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hτc.symm)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    simp at hc₁
  have hhf : h = c • f := bargmann_injective (show bargmann h = bargmann ⇑(c • f) by
    rw [bargmann_coe_smul]
    funext z
    exact hc z)
  refine ⟨c⁻¹, by rw [norm_inv, hc₁, inv_one], ?_⟩
  rw [hhf, smul_smul, inv_mul_cancel₀ hc₀, one_smul]

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on every sampling set `S ⊆ ℝ²` of lower density greater than `2`, where `ℝ²` is
identified with `ℂ`. -/
theorem does_phase_retrieval_multiGaborSystem_hermiteCombination_of_lt_lowerDensity
    {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    {S : Set (ℝ × ℝ)} (hS : 2 < lowerDensity (Complex.equivRealProd.symm '' S)) :
    does_phase_retrieval (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i)) S) := by
  rw [does_phase_retrieval_multiGaborSystem_iff_norm_stft]
  intro f h hfh
  -- The sample point `(x, ω)` corresponds to the point `x - i ω` of the Bargmann transforms.
  refine phase_equivalent_of_bargmann_eq_mul (Z := conj '' (Complex.equivRealProd.symm '' S))
    (by rwa [lowerDensity_image_conj]) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact exists_bargmann_eq_mul hP fun i ↦ hfh i w hw

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on every lattice of covolume less than `1 / 2`. -/
theorem does_phase_retrieval_multiGaborSystem_hermiteCombination_zlattice {ι : Type*}
    {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    (Λ : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hcovol : ZLattice.covolume Λ < 1 / 2) :
    does_phase_retrieval (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i)) Λ) := by
  set Γ := ZLattice.comap ℝ Λ Complex.equivRealProdCLM.toLinearMap
  have hcov : ZLattice.covolume Γ = ZLattice.covolume Λ :=
    ZLattice.covolume_comap Λ volume volume Complex.volume_preserving_equiv_real_prod
  have hset : Complex.equivRealProd.symm '' (Λ : Set (ℝ × ℝ)) = (Γ : Set ℂ) := by
    rw [ZLattice.coe_comap, Equiv.image_symm_eq_preimage]
    rfl
  refine does_phase_retrieval_multiGaborSystem_hermiteCombination_of_lt_lowerDensity hP ?_
  rw [hset, lowerDensity_zlattice, hcov]
  have h2 : (2 : ℝ) < (ZLattice.covolume Λ)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (ZLattice.covolume_pos Λ volume)]
    linarith
  simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h2

/-- The four windows `h₀` and `βₖ h₀ + h₁`, `k = 1, 2, 3`, do phase retrieval on every lattice of
covolume less than `1 / 2` if the points `β₁, β₂, β₃` of the complex plane are not collinear. -/
theorem does_phase_retrieval_multiGaborSystem_zlattice_of_not_collinear {β : Fin 3 → ℂ}
    (hβ : ¬Collinear ℝ (Set.range β)) (Λ : Submodule ℤ (ℝ × ℝ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hcovol : ZLattice.covolume Λ < 1 / 2) :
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

private lemma image_union_reflection_eq (S : Set (ℝ × ℝ)) :
    Complex.equivRealProd.symm '' (S ∪ (fun w ↦ (w.1, -w.2)) '' S) =
      conj '' (Complex.equivRealProd.symm '' S) ∪
        conj '' (conj '' (Complex.equivRealProd.symm '' S)) := by
  rw [Set.image_union, Set.union_comm, Set.image_image, Set.image_image, Set.image_image]
  congr 2 with w
  simp

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on real-valued signals on every `S ⊆ ℝ²` whose union with its reflection
`(x, ω) ↦ (x, -ω)` has lower density greater than `2`, where `ℝ²` is identified with `ℂ`. -/
theorem does_phase_retrieval_on_multiGaborSystem_hermiteCombination_of_lt_lowerDensity
    {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    {S : Set (ℝ × ℝ)}
    (hS : 2 < lowerDensity (Complex.equivRealProd.symm '' (S ∪ (fun w ↦ (w.1, -w.2)) '' S))) :
    does_phase_retrieval_on (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i)) S)
      {f | ∀ᵐ t ∂volume, (f t).im = 0} := by
  rw [does_phase_retrieval_on_iff_pointwise]
  intro f hf h hh hfh
  set Z := conj '' (Complex.equivRealProd.symm '' S)
  have hloc (z : ℂ) (hz : z ∈ Z) : ∃ τ : ℂ, ‖τ‖ = 1 ∧ bargmann f z = τ * bargmann h z ∧
      deriv (bargmann f) z = τ * deriv (bargmann h) z := by
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    refine exists_bargmann_eq_mul hP fun i ↦ ?_
    have := hfh (i, ⟨w, hw⟩)
    rwa [norm_inner_symm, multiGaborSystem, ← stft_eq_inner, norm_inner_symm,
      ← stft_eq_inner] at this
  -- For real-valued signals the Bargmann transforms are symmetric under conjugation.
  refine phase_equivalent_of_bargmann_eq_mul (Z := Z ∪ conj '' Z)
    (by rwa [← image_union_reflection_eq]) ?_
  rintro z (hz | ⟨u, hu, rfl⟩)
  · exact hloc z hz
  obtain ⟨τ, hτ, h₀, h₁⟩ := hloc u hu
  refine ⟨conj τ, by rwa [RCLike.norm_conj], ?_, ?_⟩
  · rw [bargmann_conj_of_im_eq_zero hf, bargmann_conj_of_im_eq_zero hh, h₀, map_mul]
  · rw [deriv_bargmann_conj_of_im_eq_zero hf, deriv_bargmann_conj_of_im_eq_zero hh, h₁, map_mul]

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

private lemma lowerDensity_image_shifted_rectangular {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lowerDensity (Complex.equivRealProd.symm '' ({w : ℝ × ℝ | ∃ m n : ℤ,
      w = (m * a, n * b + b / 4)} ∪ (fun w ↦ (w.1, -w.2)) '' {w | ∃ m n : ℤ,
        w = (m * a, n * b + b / 4)})) = ENNReal.ofReal (2 / (a * b)) := by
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
  rw [hset, lowerDensity_vadd, lowerDensity_zlattice, hcov]
  congr 1
  field_simp

/-- If the vectors `p i = (λᵢ, μᵢ) ∈ ℂ²` do phase retrieval, then the windows `λᵢ h₀ + μᵢ h₁` do
phase retrieval on real-valued signals on the shifted lattice `(0, b / 4) + aℤ × bℤ` if
`a b < 1`. -/
theorem does_phase_retrieval_on_multiGaborSystem_hermiteCombination_shifted_rectangular
    {ι : Type*} {P : ι → EuclideanSpace ℂ (Fin 2)} (hP : does_phase_retrieval (𝕜 := ℂ) P)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1) :
    does_phase_retrieval_on (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination (P i))
      {w | ∃ m n : ℤ, w = (m * a, n * b + b / 4)}) {f | ∀ᵐ t ∂volume, (f t).im = 0} := by
  refine does_phase_retrieval_on_multiGaborSystem_hermiteCombination_of_lt_lowerDensity hP ?_
  rw [lowerDensity_image_shifted_rectangular ha hb]
  have h2 : (2 : ℝ) < 2 / (a * b) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr h2

/-- The four windows `h₀` and `βₖ h₀ + h₁`, `k = 1, 2, 3`, do phase retrieval on real-valued
signals on the shifted lattice `(0, b / 4) + aℤ × bℤ` if `a b < 1` and the points `β₁, β₂, β₃` of
the complex plane are not collinear. -/
theorem does_phase_retrieval_on_multiGaborSystem_shifted_rectangular_of_not_collinear
    {β : Fin 3 → ℂ} (hβ : ¬Collinear ℝ (Set.range β)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b < 1) :
    does_phase_retrieval_on (𝕜 := ℂ) (multiGaborSystem (fun i ↦ hermiteCombination
      ((Fin.cons !₂[1, 0] fun k ↦ !₂[β k, 1] : Fin 4 → EuclideanSpace ℂ (Fin 2)) i))
      {w | ∃ m n : ℤ, w = (m * a, n * b + b / 4)}) {f | ∀ᵐ t ∂volume, (f t).im = 0} :=
  does_phase_retrieval_on_multiGaborSystem_hermiteCombination_shifted_rectangular
    (does_phase_retrieval_cons_iff_not_collinear.mpr hβ) ha hb hab

end PhaseRetrieval
