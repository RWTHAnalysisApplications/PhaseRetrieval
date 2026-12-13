/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Analysis.Fourier.LpSpace
import PhaseRetrieval.MeasureTheory.LpSeminorm
import PhaseRetrieval.TimeFrequency.STFT.Basic

/-!
# The short-time Fourier transform on `L²`

Time-frequency shifts act on `L²` as linear isometries, and the short-time Fourier transform
is the inner product `V_g f z = ⟪π(z) g, f⟫`, where `π(z)` is the time-frequency shift by `z` and
the inner product is conjugate-linear in its first argument. For a square-integrable window, it
defines a bounded linear operator `L²(V) → L²(V × V)` with `‖V_g f‖₂ = ‖f‖₂ ‖g‖₂`. A nonzero
window gives an injective transform.
-/

open MeasureTheory
open scoped InnerProductSpace FourierTransform ComplexConjugate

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
    𝓥 g f z = ⟪timeFrequencyShiftₗᵢ z g, f⟫_ℂ := by
  rw [stft_eq_integral_mul_conj_timeFrequencyShift, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timeFrequencyShiftₗᵢ z g] with t ht
  rw [ht, RCLike.inner_apply, mul_comm]

/-- Reflection as a linear isometry of `L²`. -/
noncomputable def reflectionₗᵢ : (V →₂[volume] ℂ) →ₗᵢ[ℂ] (V →₂[volume] ℂ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : V ↦ -t) (Measure.measurePreserving_neg volume)

/-- The `L²` reflection is represented by the pointwise reflection. -/
theorem coeFn_reflectionₗᵢ (f : V →₂[volume] ℂ) :
    reflectionₗᵢ f =ᵐ[volume] reflection f :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

/-- Chirp multiplication as a linear isometric equivalence of `L²`, whose inverse is
multiplication by the chirp `-c`. -/
noncomputable def chirpₗᵢ (c : ℝ) : (V →₂[volume] ℂ) ≃ₗᵢ[ℂ] (V →₂[volume] ℂ) where
  toFun f := (memLp_chirp_iff.mpr (Lp.memLp f)).toLp (chirp c f)
  invFun f := (memLp_chirp_iff.mpr (Lp.memLp f)).toLp (chirp (-c) f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with t ht
    rw [chirp_apply, ht]
    simp [smul_add]
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul a f] with t ht
    simp only [chirp_apply, ht, Pi.smul_apply, Circle.smul_def, smul_eq_mul]
    ring
  left_inv f := by
    refine (MemLp.toLp_congr _ (Lp.memLp f) ?_).trans (Lp.toLp_coeFn f (Lp.memLp f))
    filter_upwards [(memLp_chirp_iff.mpr (Lp.memLp f)).coeFn_toLp] with t ht
    rw [chirp_apply, ht]
    simpa using congrFun (chirp_neg_chirp c f) t
  right_inv f := by
    refine (MemLp.toLp_congr _ (Lp.memLp f) ?_).trans (Lp.toLp_coeFn f (Lp.memLp f))
    filter_upwards [(memLp_chirp_iff.mpr (Lp.memLp f)).coeFn_toLp] with t ht
    rw [chirp_apply, ht]
    simpa using congrFun (chirp_chirp_neg c f) t
  norm_map' f := by
    change ‖(memLp_chirp_iff.mpr (Lp.memLp f)).toLp (chirp c f)‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_chirp, Lp.norm_def]

/-- The `L²` chirp multiplication is represented by the pointwise chirp multiplication. -/
theorem coeFn_chirpₗᵢ (c : ℝ) (f : V →₂[volume] ℂ) :
    chirpₗᵢ c f =ᵐ[volume] chirp c f :=
  (memLp_chirp_iff.mpr (Lp.memLp f)).coeFn_toLp

private lemma ae_comp_add_nsmul_eq {F : V → ℝ} {x : V} (hper : ∀ᵐ t, F (t - x) = F t)
    (k : ℕ) : ∀ᵐ t, F (t + k • x) = F t := by
  have hx : ∀ᵐ t, F (t + x) = F t := by
    filter_upwards [(measurePreserving_add_right volume x).quasiMeasurePreserving.ae hper]
      with t ht
    rw [add_sub_cancel_right] at ht
    exact ht.symm
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [(measurePreserving_add_right volume x).quasiMeasurePreserving.ae ih, hx]
      with t h1 h2
    rw [succ_nsmul', ← add_assoc, h1, h2]

private lemma setIntegral_ball_eq_zero {F : V → ℝ} (hF : Integrable F) (hF0 : ∀ t, 0 ≤ F t)
    {x : V} (hx : x ≠ 0) (hper : ∀ k : ℕ, ∀ᵐ t, F (t + k • x) = F t) (R : ℝ) :
    ∫ t in Metric.ball 0 R, F t = 0 := by
  have hshift (k : ℕ) : ∫ t in Metric.ball 0 R, F t = ∫ t in Metric.ball (k • x) R, F t := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_right_eq_self ((Metric.ball (k • x) R).indicator F) (k • x)]
    refine integral_congr_ae ?_
    filter_upwards [hper k] with t ht
    by_cases hm : t ∈ Metric.ball (0 : V) R
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (by simpa [dist_eq_norm] using hm), ht]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (by simpa [dist_eq_norm] using hm)]
  have htail : Filter.Tendsto (fun n : ℕ ↦ ∫ t in (Metric.closedBall (0 : V) n)ᶜ, F t)
      Filter.atTop (nhds 0) := by
    have := tendsto_setIntegral_of_antitone (μ := volume) (f := F)
      (s := fun n : ℕ ↦ (Metric.closedBall (0 : V) n)ᶜ) (fun n ↦ measurableSet_closedBall.compl)
      (fun m n hmn ↦ Set.compl_subset_compl.mpr
        (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))) ⟨0, hF.integrableOn⟩
    rwa [← Set.compl_iUnion, Metric.iUnion_closedBall_nat, Set.compl_univ, setIntegral_empty]
      at this
  have hle (n : ℕ) : ∫ t in Metric.ball 0 R, F t ≤ ∫ t in (Metric.closedBall (0 : V) n)ᶜ, F t := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((n + R) / ‖x‖)
    rw [div_lt_iff₀ (norm_pos_iff.mpr hx)] at hk
    have hsub : Metric.ball (k • x) R ⊆ (Metric.closedBall (0 : V) n)ᶜ := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
      have h1 := norm_sub_norm_le (k • x) (k • x - y)
      rw [sub_sub_cancel, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at h1
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      linarith
    rw [hshift k]
    exact setIntegral_mono_set hF.integrableOn (Filter.Eventually.of_forall hF0)
      hsub.eventuallyLE
  exact le_antisymm (ge_of_tendsto' htail hle)
    (setIntegral_nonneg measurableSet_ball fun t _ ↦ hF0 t)

private lemma ae_eq_zero_of_ae_comp_sub_eq {F : V → ℝ} (hF : Integrable F) (hF0 : ∀ t, 0 ≤ F t)
    {x : V} (hx : x ≠ 0) (hper : ∀ᵐ t, F (t - x) = F t) : F =ᵐ[volume] 0 := by
  have hball (n : ℕ) : F =ᵐ[volume.restrict (Metric.ball 0 n)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hF0) hF.integrableOn).mp
      (setIntegral_ball_eq_zero hF hF0 hx (ae_comp_add_nsmul_eq hper) n)
  rw [← Measure.restrict_univ (μ := volume), ← Metric.iUnion_ball_nat (0 : V)]
  exact (ae_restrict_iUnion_iff _ _).mpr hball

private lemma ae_norm_sq_comp_sub_eq_of_eq_smul {h : V →₂[volume] ℂ} (hh : h ≠ 0) {z : V × V}
    {μ : ℂ} (hπ : timeFrequencyShiftₗᵢ z h = μ • h) :
    ∀ᵐ t, ‖h (t - z.1)‖ ^ 2 = ‖h t‖ ^ 2 := by
  have hμ : ‖μ‖ = 1 := by
    have h1 := (timeFrequencyShiftₗᵢ z).norm_map h
    rw [hπ, norm_smul] at h1
    exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hh)).mp h1
  filter_upwards [coeFn_timeFrequencyShiftₗᵢ z h, Lp.coeFn_smul μ h] with t h1 h2
  rw [hπ, h2] at h1
  have h3 := congrArg norm h1
  simp only [Pi.smul_apply, norm_smul, hμ, one_mul, timeFrequencyShift_apply,
    Circle.norm_smul] at h3
  rw [h3]

/-- A nonzero square-integrable function on `V` and a time-frequency shift of it with nonzero
time component are linearly independent. -/
theorem linearIndependent_timeFrequencyShiftₗᵢ {h : V →₂[volume] ℂ} (hh : h ≠ 0) {z : V × V}
    (hz : z.1 ≠ 0) :
    LinearIndependent ℂ ![h, timeFrequencyShiftₗᵢ z h] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  by_contra hne
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero, smul_eq_zero] at hab
    exact hne ⟨hab.resolve_right hh, rfl⟩
  have hπ : timeFrequencyShiftₗᵢ z h = (-(a / b)) • h := by
    rw [← inv_smul_smul₀ hb (timeFrequencyShiftₗᵢ z h), eq_neg_of_add_eq_zero_right hab,
      smul_neg, smul_smul, neg_smul, inv_mul_eq_div]
  have hper := ae_norm_sq_comp_sub_eq_of_eq_smul hh hπ
  have hF : Integrable fun t ↦ ‖h t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
  refine hh (Lp.eq_zero_iff_ae_eq_zero.mpr ?_)
  filter_upwards [ae_eq_zero_of_ae_comp_sub_eq hF (fun t ↦ by positivity) hz hper] with t ht
  simpa using ht

/-- Time-frequency shifting an `L²` signal translates its short-time Fourier transform in the
time-frequency plane, up to a phase factor. -/
theorem stft_timeFrequencyShiftₗᵢ (g : V → ℂ) (f : V →₂[volume] ℂ) (w z : V × V) :
    𝓥 g (timeFrequencyShiftₗᵢ w f) z = 𝐞 (-⟪w.1, z.2 - w.2⟫_ℝ) • 𝓥 g f (z - w) := by
  rw [stft_congr_ae (Filter.EventuallyEq.refl _ _) (coeFn_timeFrequencyShiftₗᵢ w f) z,
    stft_timeFrequencyShift]

/-- Shifting an `L²` signal in frequency by `η` shifts its short-time Fourier transform in
frequency: `V_g (M_η f) (x, ω) = V_g f (x, ω - η)`. -/
theorem stft_timeFrequencyShiftₗᵢ_zero (g : V → ℂ) (η : V) (f : V →₂[volume] ℂ) (w : V × V) :
    𝓥 g (timeFrequencyShiftₗᵢ ((0 : V), η) f) w = 𝓥 g f (w.1, w.2 - η) := by
  rw [stft_timeFrequencyShiftₗᵢ]
  simp only [inner_zero_left, neg_zero, AddChar.map_zero_eq_one, one_smul]
  congr 1
  ext <;> simp

/-- The short-time Fourier transform of the zero signal in `L²` vanishes. -/
theorem stft_coe_zero (g : V → ℂ) (w : V × V) : 𝓥 g ⇑(0 : V →₂[volume] ℂ) w = 0 := by
  rw [stft_congr_ae (Filter.EventuallyEq.refl _ g) (Lp.coeFn_zero ℂ 2 volume)]
  simp [stft]

/-- Multiplying the short-time Fourier transform of the `L²` reflection of a window, taken with
respect to the window itself, by `exp (πi ⟪x, ω⟫)` gives a real number. -/
theorem conj_fourierChar_smul_stft_reflectionₗᵢ (g : V →₂[volume] ℂ) (z : V × V) :
    conj (𝐞 (⟪z.1, z.2⟫_ℝ / 2) • 𝓥 g (reflectionₗᵢ g) z) =
      𝐞 (⟪z.1, z.2⟫_ℝ / 2) • 𝓥 g (reflectionₗᵢ g) z := by
  rw [stft_congr_ae (Filter.EventuallyEq.refl _ _) (coeFn_reflectionₗᵢ g) z]
  exact conj_fourierChar_smul_stft_reflection g z

/-- Multiplying an `L²` window and signal by the same chirp shears the short-time Fourier
transform in frequency, up to a phase factor. -/
theorem stft_chirpₗᵢ (c : ℝ) (g f : V →₂[volume] ℂ) (z : V × V) :
    𝓥 (chirpₗᵢ c g) (chirpₗᵢ c f) z =
      𝐞 (-(c * ‖z.1‖ ^ 2 / 2)) • 𝓥 g f (z.1, z.2 - c • z.1) := by
  rw [stft_congr_ae (coeFn_chirpₗᵢ c g) (coeFn_chirpₗᵢ c f) z, stft_chirp]

/-! ### Square integrability and the bounded transform -/

private lemma aestronglyMeasurable_mul_conj_sub (g f : V →₂[volume] ℂ) :
    AEStronglyMeasurable (fun p : V × V ↦ f p.2 * conj (g (p.2 - p.1)))
      (volume.prod volume) := by
  have hf : AEStronglyMeasurable (fun p : V × V ↦ f p.2) (volume.prod volume) :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hsub : QuasiMeasurePreserving (fun p : V × V ↦ p.2 - p.1) (volume.prod volume)
      volume :=
    (quasiMeasurePreserving_sub volume volume).comp
      Measure.measurePreserving_swap.quasiMeasurePreserving
  exact hf.mul ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hsub).star

private lemma lintegral_lintegral_enorm_mul_conj_sq (g f : V →₂[volume] ℂ) :
    ∫⁻ x, ∫⁻ t, ‖f t * conj (g (t - x))‖ₑ ^ 2 =
      (∫⁻ t, ‖f t‖ₑ ^ 2) * ∫⁻ t, ‖g t‖ₑ ^ 2 := by
  calc ∫⁻ x, ∫⁻ t, ‖f t * conj (g (t - x))‖ₑ ^ 2
      = ∫⁻ t, ∫⁻ x, ‖f t * conj (g (t - x))‖ₑ ^ 2 :=
        lintegral_lintegral_swap ((aestronglyMeasurable_mul_conj_sub g f).enorm.pow_const 2)
    _ = ∫⁻ t, ‖f t‖ₑ ^ 2 * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
        refine lintegral_congr fun t ↦ ?_
        simp_rw [enorm_mul, mul_pow, RCLike.enorm_conj]
        rw [lintegral_const_mul' _ _ (by simp), lintegral_sub_left_eq_self (‖g ·‖ₑ ^ 2) t]
    _ = (∫⁻ t, ‖f t‖ₑ ^ 2) * ∫⁻ t, ‖g t‖ₑ ^ 2 :=
        lintegral_mul_const'' _ ((Lp.aestronglyMeasurable f).enorm.pow_const 2)

private lemma lintegral_enorm_stft_sq_slice (g f : V →₂[volume] ℂ) {x : V}
    (hx : MemLp (fun t ↦ f t * conj (g (t - x))) 2) :
    ∫⁻ ω, ‖𝓥 g f (x, ω)‖ₑ ^ 2 = ∫⁻ t, ‖f t * conj (g (t - x))‖ₑ ^ 2 := by
  have hF := coeFn_fourier_toLp (integrable_mul_conj_timeShift (Lp.memLp g) (Lp.memLp f) x) hx
  have hnorm : eLpNorm (𝓕 (hx.toLp _) : V →₂[volume] ℂ) 2 volume =
      eLpNorm (fun t ↦ f t * conj (g (t - x))) 2 volume := by
    rw [← Lp.enorm_def, eLpNorm_congr_ae hx.coeFn_toLp.symm, ← Lp.enorm_def]
    exact (Lp.fourierTransformₗᵢ V ℂ).toLinearIsometry.enorm_map _
  calc ∫⁻ ω, ‖𝓥 g f (x, ω)‖ₑ ^ 2
      = ∫⁻ ω, ‖(𝓕 (hx.toLp _) : V →₂[volume] ℂ) ω‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF] with ω hω
        rw [hω, stft_eq_fourier]
    _ = ∫⁻ t, ‖f t * conj (g (t - x))‖ₑ ^ 2 := by
        rw [← eLpNorm_two_sq_eq_lintegral _ _ (Lp.aestronglyMeasurable _),
          ← eLpNorm_two_sq_eq_lintegral _ _ hx.aestronglyMeasurable, hnorm]

private lemma aestronglyMeasurable_stft (g f : V →₂[volume] ℂ) :
    AEStronglyMeasurable (𝓥 g f) := by
  have hΦ : AEStronglyMeasurable (fun p : (V × V) × V ↦ f p.2 * conj (g (p.2 - p.1.1)))
      ((volume.prod volume).prod volume) :=
    (aestronglyMeasurable_mul_conj_sub g f).comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_fst
        (QuasiMeasurePreserving.id _))
  have he : Continuous fun p : (V × V) × V ↦ 𝐞 (-⟪p.2, p.1.2⟫_ℝ) := by fun_prop
  rw [Measure.volume_eq_prod]
  exact (he.aestronglyMeasurable.smul hΦ).integral_prod_right'

/-- For almost every time `x`, Plancherel's theorem in the frequency variable applies to
`f * conj (T_x g)`; Tonelli's theorem then gives the squared norm of the transform. -/
private lemma lintegral_enorm_stft_sq (g f : V →₂[volume] ℂ) :
    ∫⁻ z, ‖𝓥 g f z‖ₑ ^ 2 = (∫⁻ t, ‖f t‖ₑ ^ 2) * ∫⁻ t, ‖g t‖ₑ ^ 2 := by
  have hfin : ∫⁻ x, ∫⁻ t, ‖f t * conj (g (t - x))‖ₑ ^ 2 < ⊤ := by
    rw [lintegral_lintegral_enorm_mul_conj_sq,
      ← eLpNorm_two_sq_eq_lintegral _ _ (Lp.aestronglyMeasurable f),
      ← eLpNorm_two_sq_eq_lintegral _ _ (Lp.aestronglyMeasurable g)]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (Lp.eLpNorm_lt_top f))
      (ENNReal.pow_lt_top (Lp.eLpNorm_lt_top g))
  have hae := ae_lt_top'
    ((aestronglyMeasurable_mul_conj_sub g f).enorm.pow_const 2).lintegral_prod_right' hfin.ne
  rw [Measure.volume_eq_prod,
    lintegral_prod _ ((aestronglyMeasurable_stft g f).enorm.pow_const 2),
    ← lintegral_lintegral_enorm_mul_conj_sq g f]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  apply lintegral_enorm_stft_sq_slice g f
  have hmeas := (integrable_mul_conj_timeShift (Lp.memLp g) (Lp.memLp f) x).aestronglyMeasurable
  rw [← eLpNorm_two_sq_eq_lintegral _ _ hmeas, ENNReal.pow_lt_top_iff] at hx
  exact hx.resolve_right two_ne_zero

private lemma eLpNorm_stft (g f : V →₂[volume] ℂ) :
    eLpNorm (𝓥 g f) 2 volume = eLpNorm f 2 volume * eLpNorm g 2 volume := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp only [eLpNorm_two_sq_eq_lintegral _ _ (aestronglyMeasurable_stft g f),
    eLpNorm_two_sq_eq_lintegral _ _ (Lp.aestronglyMeasurable f),
    eLpNorm_two_sq_eq_lintegral _ _ (Lp.aestronglyMeasurable g), mul_pow]
  exact lintegral_enorm_stft_sq g f

/-- The short-time Fourier transform of a square-integrable signal with a square-integrable window
is square integrable on the time-frequency plane. -/
theorem memLp_stft (g f : V →₂[volume] ℂ) : MemLp (𝓥 g f) 2 := by
  rw [memLp_iff, eLpNorm_stft]
  exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f) (Lp.eLpNorm_lt_top g)

/-- The short-time Fourier transform with window `g` as a bounded linear operator from `L²(V)`
to `L²(V × V)`. -/
noncomputable def stftCLM (g : V →₂[volume] ℂ) :
    (V →₂[volume] ℂ) →L[ℂ] (V × V →₂[volume] ℂ) :=
  LinearMap.mkContinuous
    { toFun f := (memLp_stft g f).toLp (𝓥 g f)
      map_add' f₁ f₂ := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [Pi.add_apply, stft_eq_inner, inner_add_right]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [Pi.smul_apply, stft_eq_inner, inner_smul_right, smul_eq_mul] }
    ‖g‖ fun f ↦ by
      change ‖(memLp_stft g f).toLp (𝓥 g f)‖ ≤ ‖g‖ * ‖f‖
      rw [Lp.norm_toLp, eLpNorm_stft, ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def, mul_comm]

/-- Scoped notation for the short-time Fourier transform as a bounded operator on `L²`. -/
scoped notation "𝓥₂" => stftCLM

/-- The `L²` short-time Fourier transform is represented by the pointwise short-time Fourier
transform. -/
theorem coeFn_stftCLM (g f : V →₂[volume] ℂ) : 𝓥₂ g f =ᵐ[volume] 𝓥 g f :=
  (memLp_stft g f).coeFn_toLp

/-- The `L²`-norm of the short-time Fourier transform is the product of the `L²`-norms of the
signal and the window. -/
theorem norm_stftCLM (g f : V →₂[volume] ℂ) : ‖𝓥₂ g f‖ = ‖f‖ * ‖g‖ := by
  change ‖(memLp_stft g f).toLp (𝓥 g f)‖ = ‖f‖ * ‖g‖
  rw [Lp.norm_toLp, eLpNorm_stft, ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def]

/-- For a nonzero window, the short-time Fourier transform of a square-integrable signal vanishes
if and only if the signal vanishes. -/
theorem stft_eq_zero_iff {g : V →₂[volume] ℂ} (hg : g ≠ 0) (f : V →₂[volume] ℂ) :
    𝓥 g f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have h₀ : 𝓥₂ g f = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [coeFn_stftCLM g f] with z hz
      rw [hz, h, Pi.zero_apply]
    have := norm_stftCLM g f
    rw [h₀, norm_zero, eq_comm, mul_eq_zero, norm_eq_zero, norm_eq_zero] at this
    exact this.resolve_right hg
  · rintro rfl
    ext z
    rw [stft_eq_inner, inner_zero_right, Pi.zero_apply]

/-- For a nonzero window, the short-time Fourier transform is injective on `L²`. -/
theorem stft_injective {g : V →₂[volume] ℂ} (hg : g ≠ 0) :
    Function.Injective fun f : V →₂[volume] ℂ ↦ 𝓥 g f := by
  intro f₁ f₂ h
  rw [← sub_eq_zero, ← stft_eq_zero_iff hg]
  ext z
  rw [stft_eq_inner, inner_sub_right, ← stft_eq_inner, ← stft_eq_inner]
  exact sub_eq_zero.mpr (congrFun h z)

end PhaseRetrieval
