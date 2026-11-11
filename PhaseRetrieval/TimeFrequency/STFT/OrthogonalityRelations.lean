/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Analysis.Fourier.LpSpace
import PhaseRetrieval.TimeFrequency.STFT.L2
import PhaseRetrieval.MeasureTheory.LpSeminorm

/-!
# Orthogonality relations for the short-time Fourier transform

For square-integrable window and signal, the short-time Fourier transform is square integrable on
the time-frequency plane, so the short-time Fourier transform with window `g` is a bounded linear
operator `L²(V) → L²(V × V)`. The inner products of two transforms factor as
`⟪V_{g₁} f₁, V_{g₂} f₂⟫ = ⟪f₁, f₂⟫ * conj ⟪g₁, g₂⟫` (Moyal's formula). In particular
`‖V_g f‖₂ = ‖f‖₂ ‖g‖₂`, so the short-time Fourier transform with a nonzero window is injective
on `L²`.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate FourierTransform

namespace PhaseRetrieval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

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
    ∫⁻ ω, ‖stft g f (x, ω)‖ₑ ^ 2 = ∫⁻ t, ‖f t * conj (g (t - x))‖ₑ ^ 2 := by
  have hF := coeFn_fourier_toLp (integrable_mul_conj_timeShift (Lp.memLp g) (Lp.memLp f) x) hx
  have hnorm : eLpNorm (𝓕 (hx.toLp _) : V →₂[volume] ℂ) 2 volume =
      eLpNorm (fun t ↦ f t * conj (g (t - x))) 2 volume := by
    rw [← Lp.enorm_def, eLpNorm_congr_ae hx.coeFn_toLp.symm, ← Lp.enorm_def]
    exact (Lp.fourierTransformₗᵢ V ℂ).toLinearIsometry.enorm_map _
  calc ∫⁻ ω, ‖stft g f (x, ω)‖ₑ ^ 2
      = ∫⁻ ω, ‖(𝓕 (hx.toLp _) : V →₂[volume] ℂ) ω‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF] with ω hω
        rw [hω, stft_eq_fourier]
    _ = ∫⁻ t, ‖f t * conj (g (t - x))‖ₑ ^ 2 := by
        rw [← eLpNorm_two_sq_eq_lintegral _ _ (Lp.aestronglyMeasurable _),
          ← eLpNorm_two_sq_eq_lintegral _ _ hx.aestronglyMeasurable, hnorm]

private lemma aestronglyMeasurable_stft (g f : V →₂[volume] ℂ) :
    AEStronglyMeasurable (stft g f) := by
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
    ∫⁻ z, ‖stft g f z‖ₑ ^ 2 = (∫⁻ t, ‖f t‖ₑ ^ 2) * ∫⁻ t, ‖g t‖ₑ ^ 2 := by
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
    eLpNorm (stft g f) 2 volume = eLpNorm f 2 volume * eLpNorm g 2 volume := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp only [eLpNorm_two_sq_eq_lintegral _ _ (aestronglyMeasurable_stft g f),
    eLpNorm_two_sq_eq_lintegral _ _ (Lp.aestronglyMeasurable f),
    eLpNorm_two_sq_eq_lintegral _ _ (Lp.aestronglyMeasurable g), mul_pow]
  exact lintegral_enorm_stft_sq g f

/-- The short-time Fourier transform of a square-integrable signal with a square-integrable window
is square integrable on the time-frequency plane. -/
theorem memLp_stft (g f : V →₂[volume] ℂ) : MemLp (stft g f) 2 := by
  rw [memLp_iff, eLpNorm_stft]
  exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top f) (Lp.eLpNorm_lt_top g)

/-- The short-time Fourier transform with window `g` as a bounded linear operator from `L²(V)`
to `L²(V × V)`. -/
noncomputable def stftCLM (g : V →₂[volume] ℂ) :
    (V →₂[volume] ℂ) →L[ℂ] (V × V →₂[volume] ℂ) :=
  LinearMap.mkContinuous
    { toFun f := (memLp_stft g f).toLp (stft g f)
      map_add' f₁ f₂ := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [Pi.add_apply, stft_eq_inner, inner_add_right]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [Pi.smul_apply, stft_eq_inner, inner_smul_right, smul_eq_mul] }
    ‖g‖ fun f ↦ by
      change ‖(memLp_stft g f).toLp (stft g f)‖ ≤ ‖g‖ * ‖f‖
      rw [Lp.norm_toLp, eLpNorm_stft, ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def, mul_comm]

/-- The `L²` short-time Fourier transform is represented by the pointwise short-time Fourier
transform. -/
theorem coeFn_stftCLM (g f : V →₂[volume] ℂ) : stftCLM g f =ᵐ[volume] stft g f :=
  (memLp_stft g f).coeFn_toLp

private lemma stftCLM_add_left (g₁ g₂ f : V →₂[volume] ℂ) :
    stftCLM (g₁ + g₂) f = stftCLM g₁ f + stftCLM g₂ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_stftCLM (g₁ + g₂) f, coeFn_stftCLM g₁ f, coeFn_stftCLM g₂ f,
    Lp.coeFn_add (stftCLM g₁ f) (stftCLM g₂ f)] with z h h₁ h₂ h₃
  rw [h, h₃, Pi.add_apply, h₁, h₂, stft_eq_inner, stft_eq_inner, stft_eq_inner, map_add,
    inner_add_left]

private lemma stftCLM_smul_left (c : ℂ) (g f : V →₂[volume] ℂ) :
    stftCLM (c • g) f = conj c • stftCLM g f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_stftCLM (c • g) f, coeFn_stftCLM g f,
    Lp.coeFn_smul (conj c) (stftCLM g f)] with z h h₁ h₂
  rw [h, h₂, Pi.smul_apply, h₁, stft_eq_inner, stft_eq_inner, map_smul, inner_smul_left,
    smul_eq_mul]

/-- The `L²`-norm of the short-time Fourier transform is the product of the `L²`-norms of the
signal and the window. -/
theorem norm_stftCLM (g f : V →₂[volume] ℂ) : ‖stftCLM g f‖ = ‖f‖ * ‖g‖ := by
  change ‖(memLp_stft g f).toLp (stft g f)‖ = ‖f‖ * ‖g‖
  rw [Lp.norm_toLp, eLpNorm_stft, ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def]

/-- Moyal's formula for a single window, by polarization of the norm identity in the signal. -/
private lemma inner_stftCLM_same_window (g f₁ f₂ : V →₂[volume] ℂ) :
    ⟪stftCLM g f₁, stftCLM g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪g, g⟫_ℂ := by
  have hn (h : V →₂[volume] ℂ) : ⟪stftCLM g h, stftCLM g h⟫_ℂ = ⟪h, h⟫_ℂ * ⟪g, g⟫_ℂ := by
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
    ⟪stftCLM g₁ f₁, stftCLM g₂ f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * conj ⟪g₁, g₂⟫_ℂ := by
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

/-- For a nonzero window, the short-time Fourier transform of a square-integrable signal vanishes
if and only if the signal vanishes. -/
theorem stft_eq_zero_iff {g : V →₂[volume] ℂ} (hg : g ≠ 0) (f : V →₂[volume] ℂ) :
    stft g f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have h₀ : stftCLM g f = 0 := by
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
    Function.Injective fun f : V →₂[volume] ℂ ↦ stft g f := by
  intro f₁ f₂ h
  rw [← sub_eq_zero, ← stft_eq_zero_iff hg]
  ext z
  rw [stft_eq_inner, inner_sub_right, ← stft_eq_inner, ← stft_eq_inner]
  exact sub_eq_zero.mpr (congrFun h z)

end PhaseRetrieval
