/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Analysis.Complex.UniquenessSets
import PhaseRetrieval.Analysis.Complex.LatticeSigma
import PhaseRetrieval.Analysis.Complex.Polyanalytic
import PhaseRetrieval.MeasureTheory.LpSeminorm
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

/-!
# Fock spaces

The Fock space `F²_α` consists of the entire functions that are square integrable against the
Gaussian measure `(α / π) exp (-α |z|²) dz` on `ℂ`. Point evaluations are bounded,
`|F z| ≤ ‖F‖ exp (α |z|² / 2)`, so `F²_α` lies in the class of entire functions of Gaussian growth
`α`, and every set of lower density greater than `α / π` is a set of uniqueness for `F²_α`, as is
every shifted lattice of covolume at most `π / α`.
The polyanalytic Fock space `𝒫ⁿ_α` consists of the square integrable polyanalytic functions of
order `n`, and `𝒫¹_α = F²_α`.
-/

open MeasureTheory Real
open scoped ENNReal ComplexConjugate Pointwise

namespace PhaseRetrieval

/-- The Gaussian measure `(α / π) exp (-α |z|²) dz` on `ℂ`. It is intended for `α > 0`; for
`α ≤ 0` it is the zero measure. -/
noncomputable def fockMeasure (α : ℝ) : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (α / π * Real.exp (-α * ‖z‖ ^ 2))

/-- The Fock space `F²_α` of entire functions that are square integrable against the Gaussian
measure `fockMeasure α`. -/
noncomputable def fockSpace (α : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {F | Differentiable ℂ F ∧ MemLp F 2 (fockMeasure α)}
  add_mem' hF hG := ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  zero_mem' := ⟨differentiable_const 0, MemLp.zero⟩
  smul_mem' c _ hF := ⟨hF.1.const_smul c, hF.2.const_smul c⟩

private lemma enorm_sq_le_lintegral_circle {G : ℂ → ℂ} (hG : Differentiable ℂ G) (r : ℝ) :
    ENNReal.ofReal (2 * π) * ‖G 0‖ₑ ^ 2 ≤
      ∫⁻ θ in Set.Ioo (-π) π, ‖G (Complex.polarCoord.symm (r, θ))‖ₑ ^ 2 := by
  have hmv : circleAverage (fun w ↦ G w ^ 2) 0 r = G 0 ^ 2 :=
    (hG.pow 2).diffContOnCl.circleAverage
  have hcm (θ : ℝ) : circleMap 0 r θ = Complex.polarCoord.symm (r, θ) := by
    simp [circleMap, Complex.exp_mul_I]
  rw [circleAverage_eq_integral_add (-π), intervalIntegral.integral_comp_add_right
    (fun θ ↦ G (circleMap 0 r θ) ^ 2), zero_add, show 2 * π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos])] at hmv
  calc ENNReal.ofReal (2 * π) * ‖G 0‖ₑ ^ 2
      = ‖∫ θ in Set.Ioc (-π) π, G (circleMap 0 r θ) ^ 2‖ₑ := by
        rw [← enorm_pow, ← hmv, enorm_smul, Real.enorm_eq_ofReal (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]
    _ ≤ ∫⁻ θ in Set.Ioc (-π) π, ‖G (circleMap 0 r θ) ^ 2‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ θ in Set.Ioo (-π) π, ‖G (Complex.polarCoord.symm (r, θ))‖ₑ ^ 2 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        simp_rw [hcm, enorm_pow]

private lemma lintegral_radial {α : ℝ} (hα : 0 < α) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (α / π * Real.exp (-α * r ^ 2)) =
      ENNReal.ofReal (2 * π)⁻¹ := by
  have hint : Integrable fun r : ℝ ↦ r * (α / π * Real.exp (-α * r ^ 2)) := by
    simpa [mul_left_comm] using (integrable_mul_exp_neg_mul_sq hα).const_mul (α / π)
  have hc := integral_mul_cexp_neg_mul_sq (b := (α : ℂ)) (by simpa using hα)
  have hr : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-α * r ^ 2) = (2 * α)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    simpa [Complex.ofReal_exp] using hc
  have hI : ∫ r in Set.Ioi (0 : ℝ), r * (α / π * Real.exp (-α * r ^ 2)) = (2 * π)⁻¹ := by
    simp_rw [mul_left_comm _ (α / π)]
    rw [integral_const_mul, hr]
    field_simp
  simp_rw [← ENNReal.ofReal_mul' (by positivity : (0 : ℝ) ≤ α / π * Real.exp _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn, hI]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_nonneg (le_of_lt hr) (by positivity)

private lemma enorm_sq_zero_le_lintegral {α : ℝ} (hα : 0 < α) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) : ‖G 0‖ₑ ^ 2 ≤ ∫⁻ w, ‖G w‖ₑ ^ 2 ∂fockMeasure α := by
  have hd : Measurable fun w : ℂ ↦ ENNReal.ofReal (α / π * Real.exp (-α * ‖w‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hGm : Measurable fun w ↦ ‖G w‖ₑ ^ 2 := hG.continuous.measurable.enorm.pow_const 2
  have hpolar : Continuous fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hmeas := (ENNReal.measurable_ofReal.comp measurable_fst).smul
    ((hd.mul hGm).comp hpolar.measurable)
  rw [fockMeasure, lintegral_withDensity_eq_lintegral_mul _ hd hGm,
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (by exact hmeas.aemeasurable)]
  calc ‖G 0‖ₑ ^ 2
      = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (α / π * Real.exp (-α * r ^ 2)) *
          (ENNReal.ofReal (2 * π) * ‖G 0‖ₑ ^ 2) := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_radial hα, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
        have hn (θ : ℝ) : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
        simp only [Pi.mul_apply, smul_eq_mul, hn]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
        gcongr
        exact enorm_sq_le_lintegral_circle hG r

private lemma fockWeight_mul_norm_sq (α : ℝ) (z w : ℂ) :
    α / π * Real.exp (-α * ‖w‖ ^ 2) *
        ‖Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 =
      α / π * Real.exp (-α * ‖w + z‖ ^ 2) := by
  rw [Complex.norm_exp, sq (Real.exp _), mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.neg_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im]
  ring

/-- The weighted translation `F ↦ F (· + z) exp (-α * conj z * · - α |z|² / 2)` preserves the
Fock norm. -/
private lemma lintegral_enorm_sq_shift {α : ℝ} (hα : 0 < α) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (z : ℂ) :
    ∫⁻ w, ‖F (w + z) * Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))‖ₑ ^ 2
        ∂fockMeasure α = ∫⁻ w, ‖F w‖ₑ ^ 2 ∂fockMeasure α := by
  have hd : Measurable fun w : ℂ ↦ ENNReal.ofReal (α / π * Real.exp (-α * ‖w‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hG : Continuous fun w ↦
      F (w + z) * Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) :=
    (hF.continuous.comp (continuous_add_const z)).mul (by fun_prop)
  rw [fockMeasure, lintegral_withDensity_eq_lintegral_mul _ hd
    (hG.measurable.enorm.pow_const 2), lintegral_withDensity_eq_lintegral_mul _ hd
    (hF.continuous.measurable.enorm.pow_const 2)]
  conv_rhs => rw [← lintegral_add_right_eq_self _ z]
  congr 1 with w
  simp only [Pi.mul_apply, enorm_mul, mul_pow]
  rw [← ofReal_norm (Complex.exp _), ← ENNReal.ofReal_pow (norm_nonneg _), mul_left_comm,
    ← ENNReal.ofReal_mul (by positivity), fockWeight_mul_norm_sq, mul_comm]

/-- Point evaluations on the Fock space are bounded: `|F z| ≤ ‖F‖ exp (α |z|² / 2)`. -/
theorem norm_le_of_mem_fockSpace {α : ℝ} (hα : 0 < α) {F : ℂ → ℂ} (hF : F ∈ fockSpace α)
    (z : ℂ) : ‖F z‖ ≤ (eLpNorm F 2 (fockMeasure α)).toReal * Real.exp (α / 2 * ‖z‖ ^ 2) := by
  -- Shift `z` to the origin by a norm-preserving weighted translation.
  set G : ℂ → ℂ := fun w ↦
    F (w + z) * Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))
  have hG : Differentiable ℂ G := (hF.1.comp (differentiable_id.add_const z)).mul (by fun_prop)
  have hle : ‖G 0‖ₑ ≤ eLpNorm F 2 (fockMeasure α) := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
    rw [eLpNorm_two_sq_eq_lintegral _ _ hF.2.aestronglyMeasurable,
      ← lintegral_enorm_sq_shift hα hF.1 z]
    exact enorm_sq_zero_le_lintegral hα hG
  have hG0 : ‖G 0‖ = ‖F z‖ * Real.exp (-(α / 2 * ‖z‖ ^ 2)) := by
    simp only [G, zero_add, mul_zero, neg_zero, zero_sub, ← Complex.ofReal_neg, norm_mul,
      Complex.norm_exp_ofReal]
  have hN := ENNReal.toReal_mono hF.2.eLpNorm_ne_top hle
  rw [toReal_enorm, hG0] at hN
  calc ‖F z‖ = ‖F z‖ * Real.exp (-(α / 2 * ‖z‖ ^ 2)) * Real.exp (α / 2 * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := by gcongr

/-- Functions in the Fock space `F²_α` have Gaussian growth `exp (α |z|² / 2)`. -/
theorem fockSpace_subset_entireGaussianGrowth {α : ℝ} (hα : 0 < α) :
    (fockSpace α : Set (ℂ → ℂ)) ⊆ entireGaussianGrowth α :=
  fun _ hF ↦ ⟨hF.1, _, norm_le_of_mem_fockSpace hα hF⟩

/-- Every set of lower density greater than `α / π` is a set of uniqueness for `F²_α`. -/
theorem isUniquenessSet_fockSpace_of_lt_lowerDensity {Z : Set ℂ} {α : ℝ} (hα : 0 < α)
    (hZ : ENNReal.ofReal (α / π) < lowerDensity Z) :
    IsUniquenessSet (fockSpace α : Set (ℂ → ℂ)) Z :=
  (isUniquenessSet_iff_isVanishingUniquenessSet (fockSpace α)).mpr <|
    isVanishingUniquenessSet_of_subset (fockSpace_subset_entireGaussianGrowth hα)
      (isVanishingUniquenessSet_entireGaussianGrowth_of_lt_lowerDensity hZ)

private lemma shift_mem_fockSpace {α : ℝ} (hα : 0 < α) {F : ℂ → ℂ} (hF : F ∈ fockSpace α)
    (z : ℂ) : (fun w ↦ F (w + z) * Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))) ∈
      fockSpace α := by
  have hG : Differentiable ℂ fun w ↦
      F (w + z) * Complex.exp (-(α * conj z * w) - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) :=
    (hF.1.comp (differentiable_id.add_const z)).mul (by fun_prop)
  refine ⟨hG, lt_of_le_of_lt ?_ hF.2⟩
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (le_of_eq ?_)
  rw [eLpNorm_two_sq_eq_lintegral _ _ hG.continuous.aestronglyMeasurable,
    eLpNorm_two_sq_eq_lintegral _ _ hF.2.aestronglyMeasurable,
    lintegral_enorm_sq_shift hα hF.1 z]

/-- A modified σ-function of `Γ` is not square integrable against the Gaussian measure of the
critical weight `π / s`, as its weighted modulus is `Γ`-periodic. -/
private lemma lintegral_enorm_sq_eq_top {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {S : ℂ → ℂ} (hS : IsModifiedSigma Γ S) :
    ∫⁻ z, ‖S z‖ₑ ^ 2 ∂fockMeasure (π / ZLattice.covolume Γ) = ∞ := by
  set s := ZLattice.covolume Γ
  have hs : 0 < s := ZLattice.covolume_pos Γ volume
  set Q : ℂ → ℝ := fun z ↦ ‖S z‖ * Real.exp (-π / (2 * s) * ‖z‖ ^ 2)
  have hQ : Continuous Q := hS.1.continuous.norm.mul (by fun_prop)
  have hd : Measurable fun z : ℂ ↦ ENNReal.ofReal (π / s / π * Real.exp (-(π / s) * ‖z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have heq (z : ℂ) : ENNReal.ofReal (π / s / π * Real.exp (-(π / s) * ‖z‖ ^ 2)) * ‖S z‖ₑ ^ 2 =
      ENNReal.ofReal (Q z ^ 2 / s) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Q, mul_pow, sq (Real.exp _), ← Real.exp_add]
    field_simp
    ring_nf
  have hper (γ : Γ) (z : ℂ) : Q (γ +ᵥ z) = Q z := by
    rw [Submodule.vadd_def, vadd_eq_add, add_comm]
    exact hS.2.2.2 γ γ.2 z
  have : VAddInvariantMeasure Γ ℂ volume :=
    (inferInstance : VAddInvariantMeasure Γ.toAddSubgroup ℂ volume)
  set b := Module.Free.chooseBasis ℤ Γ
  have hD := ZLattice.isAddFundamentalDomain b volume
  rw [fockMeasure, lintegral_withDensity_eq_lintegral_mul _ hd
    (hS.1.continuous.measurable.enorm.pow_const 2)]
  simp_rw [Pi.mul_apply, heq]
  rw [hD.lintegral_eq_tsum'']
  simp_rw [hper]
  have : Nontrivial Γ := Module.nontrivial_of_finrank_pos (R := ℤ) (by
    rw [ZLattice.rank ℝ Γ, Complex.finrank_real_complex]
    norm_num)
  have : Infinite Γ := Module.Free.infinite ℤ Γ
  refine ENNReal.tsum_const_eq_top_of_ne_zero ?_
  -- The weighted modulus vanishes only on the null set `Γ`.
  have hΓ : volume (Γ : Set ℂ) = 0 :=
    (Set.countable_coe_iff.mp (inferInstance : Countable Γ)).measure_zero _
  have hsupp : (Γ : Set ℂ)ᶜ ⊆ Function.support fun x ↦ ENNReal.ofReal (Q x ^ 2 / s) := fun x hx ↦ by
    have : 0 < Q x := mul_pos (norm_pos_iff.mpr ((hS.2.1 x).not.mpr hx)) (Real.exp_pos _)
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  refine ((lintegral_pos_iff_support ((hQ.measurable.pow_const 2).div_const s).ennreal_ofReal).mpr
    (lt_of_lt_of_le ?_ (measure_mono hsupp))).ne'
  rw [Measure.restrict_apply' (ZSpan.fundamentalDomain_measurableSet _), Set.inter_comm,
    ← Set.sdiff_eq, measure_sdiff_null hΓ]
  exact pos_iff_ne_zero.mpr (ZSpan.measure_fundamentalDomain_ne_zero _)

private lemma sub_map_analyticOrderAt_nonneg {a : ℕ∞} {n : ℕ} (h : (n : ℕ∞) ≤ a) :
    (0 : WithTop ℤ) ≤ a.map (↑) - (n : ℕ∞).map (↑) := by
  induction a using ENat.recTopCoe with
  | top => simp
  | coe m =>
    simp only [ENat.map_natCast, Nat.cast_le] at *
    rw [show ((m : ℤ) : WithTop ℤ) - ((n : ℤ) : WithTop ℤ) = ((m - n : ℤ) : WithTop ℤ) from rfl]
    exact_mod_cast (by omega : (0 : ℤ) ≤ m - n)

/-- An entire function vanishing on `Γ` is divisible by a modified σ-function of `Γ`. -/
private lemma exists_eq_mul_of_isModifiedSigma {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {S : ℂ → ℂ} (hS : IsModifiedSigma Γ S) {H : ℂ → ℂ}
    (hH : Differentiable ℂ H) (hzero : ∀ γ ∈ Γ, H γ = 0) :
    ∃ G, Differentiable ℂ G ∧ ∀ z, H z = G z * S z := by
  have hm : MeromorphicOn (H / S) Set.univ := fun z _ ↦
    (hH.analyticAt z).meromorphicAt.div (hS.1.analyticAt z).meromorphicAt
  set G := toMeromorphicNFOn (H / S) Set.univ
  have hG (z : ℂ) : AnalyticAt ℂ G z := by
    refine (meromorphicNFOn_toMeromorphicNFOn _ _
      (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
    rw [meromorphicOrderAt_congr (hm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)),
      meromorphicOrderAt_div (hH.analyticAt z).meromorphicAt (hS.1.analyticAt z).meromorphicAt,
      (hH.analyticAt z).meromorphicOrderAt_eq, (hS.1.analyticAt z).meromorphicOrderAt_eq]
    by_cases hz : z ∈ Γ
    · rw [hS.2.2.1 z hz, ← Nat.cast_one]
      refine sub_map_analyticOrderAt_nonneg (Order.one_le_iff_ne_zero.mpr ?_)
      exact (hH.analyticAt z).analyticOrderAt_ne_zero.mpr (hzero z hz)
    · rw [(hS.1.analyticAt z).analyticOrderAt_eq_zero.mpr ((hS.2.1 z).not.mpr hz), ← Nat.cast_zero]
      exact sub_map_analyticOrderAt_nonneg zero_le
  have hGeq (z : ℂ) (hz : S z ≠ 0) : G z = H z / S z := by
    rw [show G z = _ from toMeromorphicNFOn_eq_toMeromorphicNFAt hm (Set.mem_univ z),
      toMeromorphicNFAt_eq_self.mpr ((hH.analyticAt z).div (hS.1.analyticAt z) hz).meromorphicNFAt]
    rfl
  refine ⟨G, fun z ↦ (hG z).differentiableAt, fun z ↦ ?_⟩
  by_cases hz : S z = 0
  · rw [hz, mul_zero]
    exact hzero z ((hS.2.1 z).mp hz)
  · rw [hGeq z hz, div_mul_cancel₀ _ hz]

/-- Two distinct points of `Γ` are at distance at least `2 δ` for some `0 < δ ≤ 1`. -/
private lemma exists_le_dist_zlattice (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → 2 * δ ≤ dist γ γ' := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete {(0 : Γ)}) 0 rfl
  refine ⟨min 1 (ε / 2), by positivity, min_le_left _ _, fun γ hγ γ' hγ' hne ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans ?_
  rw [mul_div_cancel₀ _ two_ne_zero]
  by_contra! h
  have h0 : (⟨γ - γ', Γ.sub_mem hγ hγ'⟩ : Γ) ∈ Metric.ball 0 ε := by
    rwa [Metric.mem_ball, Subtype.dist_eq, ZeroMemClass.coe_zero, dist_zero_right, ← dist_eq_norm]
  exact hne (sub_eq_zero.mp (congrArg Subtype.val (hball h0)))

/-- If `G S` grows at most like `exp (π |z|² / (2 s))` for a modified σ-function `S` of `Γ`, then
the entire function `G` is bounded. -/
private lemma exists_norm_le_of_isModifiedSigma {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {S : ℂ → ℂ} (hS : IsModifiedSigma Γ S) {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {M : ℝ}
    (hM : ∀ z, ‖G z * S z‖ ≤ M * Real.exp (π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2)) :
    ∃ C, ∀ z, ‖G z‖ ≤ C := by
  obtain ⟨c, hc, hlow⟩ := le_norm_of_isModifiedSigma hS
  obtain ⟨δ, hδ, hδ₁, hsep⟩ := exists_le_dist_zlattice Γ
  -- Away from `Γ`, the lower bound on `S` bounds `G`.
  have hfar (z : ℂ) (hz : δ ≤ Metric.infDist z Γ) : ‖G z‖ ≤ M / (c * δ) := by
    set E := Real.exp (π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2)
    have hE : 0 < E := Real.exp_pos _
    have hmin : c * δ ≤ c * min 1 (Metric.infDist z Γ) :=
      mul_le_mul_of_nonneg_left (le_min hδ₁ hz) hc.le
    have hS' : c * δ * E ≤ ‖S z‖ := (mul_le_mul_of_nonneg_right hmin hE.le).trans (hlow z)
    rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right hE, mul_assoc]
    calc ‖G z‖ * (c * δ * E) ≤ ‖G z‖ * ‖S z‖ := mul_le_mul_of_nonneg_left hS' (norm_nonneg _)
      _ ≤ M * E := by rw [← norm_mul]; exact hM z
  -- Near `Γ`, the maximum principle on a disc around a lattice point applies.
  refine ⟨M / (c * δ), fun z ↦ ?_⟩
  rcases le_or_gt δ (Metric.infDist z Γ) with hz | hz
  · exact hfar z hz
  obtain ⟨γ, hγ, hzγ⟩ := (Metric.infDist_lt_iff ⟨0, Γ.zero_mem⟩).mp hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hG.diffContOnCl
    (fun w hw ↦ hfar w ?_) (subset_closure (Metric.mem_ball.mpr hzγ))
  rw [frontier_ball γ hδ.ne', Metric.mem_sphere] at hw
  refine (Metric.le_infDist ⟨0, Γ.zero_mem⟩).mpr fun γ' hγ' ↦ ?_
  rcases eq_or_ne γ γ' with rfl | hne
  · exact hw.ge
  · linarith [hsep γ hγ γ' hγ' hne, dist_triangle_left γ γ' w]

/-- Every shifted lattice of covolume at most `π / α` is a set of uniqueness for `F²_α`. -/
theorem isUniquenessSet_fockSpace_vadd_zlattice {α : ℝ} (hα : 0 < α) (Γ : Submodule ℤ ℂ)
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hcovol : ZLattice.covolume Γ ≤ π / α) (v : ℂ) :
    IsUniquenessSet (fockSpace α : Set (ℂ → ℂ)) (v +ᵥ (Γ : Set ℂ)) := by
  refine (isUniquenessSet_iff_isVanishingUniquenessSet (fockSpace α)).mpr fun F hF hzero ↦ ?_
  have hcov := ZLattice.covolume_pos Γ volume
  rcases hcovol.lt_or_eq with hlt | heq
  · -- Below the critical covolume, the shifted lattice is too dense.
    refine (isUniquenessSet_fockSpace_of_lt_lowerDensity hα ?_).isVanishingUniquenessSet
      (zero_mem _) F hF hzero
    rw [lowerDensity_vadd, lowerDensity_zlattice, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hcov),
      div_lt_iff₀ Real.pi_pos, inv_mul_eq_div, lt_div_iff₀ hcov]
    rw [lt_div_iff₀ hα] at hlt
    linarith
  -- At the critical covolume, divide the shifted function by a modified σ-function.
  obtain ⟨S, hS⟩ := exists_isModifiedSigma Γ
  set H := fun w ↦ F (w + v) * Complex.exp (-(α * conj v * w) - ((α / 2 * ‖v‖ ^ 2 : ℝ) : ℂ))
  have hH : H ∈ fockSpace α := shift_mem_fockSpace hα hF v
  have hHΓ (γ : ℂ) (hγ : γ ∈ Γ) : H γ = 0 := by
    simp only [H, hzero ⟨γ, hγ, add_comm v γ⟩, Pi.zero_apply, zero_mul]
  obtain ⟨G, hG, hHG⟩ := exists_eq_mul_of_isModifiedSigma hS hH.1 hHΓ
  have hα' : π / (2 * ZLattice.covolume Γ) = α / 2 := by
    rw [heq]
    field_simp
  obtain ⟨C, hC⟩ := exists_norm_le_of_isModifiedSigma hS hG fun z ↦ by
    rw [← hHG, hα']
    exact norm_le_of_mem_fockSpace hα hH z
  have hconst (z : ℂ) : G z = G 0 := hG.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨w, rfl⟩; exact hC w⟩) z 0
  -- `G` vanishes, since `S` is not square integrable.
  have hG0 : G 0 = 0 := by
    by_contra hG0
    have hHS : H = fun z ↦ G 0 * S z := funext fun z ↦ (hHG z).trans (by rw [hconst])
    have htop := ENNReal.pow_ne_top (n := 2) hH.2.eLpNorm_lt_top.ne
    rw [eLpNorm_two_sq_eq_lintegral _ _ hH.2.aestronglyMeasurable, hHS] at htop
    simp_rw [enorm_mul, mul_pow] at htop
    rw [lintegral_const_mul' _ _ (by simp), show α = π / ZLattice.covolume Γ by
      rw [heq]; field_simp, lintegral_enorm_sq_eq_top hS, ENNReal.mul_top (by simpa)] at htop
    exact htop rfl
  funext z
  have h : H (z - v) = 0 := by rw [hHG, hconst, hG0, zero_mul]
  simpa only [H, sub_add_cancel, mul_eq_zero, Complex.exp_ne_zero, or_false, Pi.zero_apply] using h

/-- The (full) polyanalytic Fock space `𝒫ⁿ_α` of polyanalytic functions of order `n` that are
square integrable against the Gaussian measure `fockMeasure α`. -/
noncomputable def polyanalyticFockSpace (n : ℕ) (α : ℝ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {U | IsPolyanalytic n U ∧ MemLp U 2 (fockMeasure α)}
  add_mem' hU hV := ⟨isPolyanalytic_add hU.1 hV.1, hU.2.add hV.2⟩
  zero_mem' := ⟨⟨0, fun _ ↦ differentiable_const (0 : ℂ), fun z ↦ by simp⟩, MemLp.zero⟩
  smul_mem' c _ hU := ⟨isPolyanalytic_const_smul c hU.1, hU.2.const_smul c⟩

/-- The polyanalytic Fock space of order `1` is the Fock space. -/
theorem polyanalyticFockSpace_one (α : ℝ) : polyanalyticFockSpace 1 α = fockSpace α :=
  Submodule.ext fun _ ↦ and_congr_left' isPolyanalytic_one_iff

/-- Raising the order `n` or the parameter `α` enlarges the polyanalytic Fock space. -/
theorem polyanalyticFockSpace_mono {n m : ℕ} {α β : ℝ} (hnm : n ≤ m) (hα : 0 < α)
    (hαβ : α ≤ β) : polyanalyticFockSpace n α ≤ polyanalyticFockSpace m β := by
  have hβ : 0 < β := hα.trans_le hαβ
  intro U hU
  refine ⟨isPolyanalytic_of_le hnm hU.1,
    hU.2.of_measure_le_smul (ENNReal.ofReal_ne_top (r := β / α)) ?_⟩
  rw [fockMeasure, fockMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc β / π * Real.exp (-β * ‖z‖ ^ 2) ≤ β / π * Real.exp (-α * ‖z‖ ^ 2) := by
        gcongr
    _ = β / α * (α / π * Real.exp (-α * ‖z‖ ^ 2)) := by
        field_simp

/-- A continuous function is square integrable against `fockMeasure α` if and only if its squared
modulus is integrable against the Gaussian weight. -/
theorem memLp_fockMeasure_iff {α : ℝ} {U : ℂ → ℂ} (hU : Continuous U) :
    MemLp U 2 (fockMeasure α) ↔
      ∫⁻ z, ENNReal.ofReal (α / π * Real.exp (-α * ‖z‖ ^ 2)) * ‖U z‖ₑ ^ 2 < ⊤ := by
  have hd : Measurable fun z : ℂ ↦ ENNReal.ofReal (α / π * Real.exp (-α * ‖z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hsq : eLpNorm U 2 (fockMeasure α) ^ 2 =
      ∫⁻ z, ENNReal.ofReal (α / π * Real.exp (-α * ‖z‖ ^ 2)) * ‖U z‖ₑ ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral _ _ hU.aestronglyMeasurable, fockMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hd (hU.measurable.enorm.pow_const 2)]
    rfl
  rw [← hsq]
  constructor
  · exact fun h ↦ ENNReal.pow_lt_top h.eLpNorm_lt_top
  · intro h
    rw [memLp_iff]
    simpa using h

private lemma fockWeight_mul_norm_sq_le {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β) {v u : ℂ} {z : ℂ}
    (hv : ‖v‖ ≤ M * Real.exp (α / 2 * ‖z‖ ^ 2)) :
    (α + β) / π * Real.exp (-(α + β) * ‖z‖ ^ 2) * ‖v * u‖ ^ 2 ≤
      (α + β) / β * M ^ 2 * (β / π * Real.exp (-β * ‖z‖ ^ 2) * ‖u‖ ^ 2) := by
  have he : Real.exp (-(α + β) * ‖z‖ ^ 2) * Real.exp (α / 2 * ‖z‖ ^ 2) ^ 2 =
      Real.exp (-β * ‖z‖ ^ 2) := by
    rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc (α + β) / π * Real.exp (-(α + β) * ‖z‖ ^ 2) * ‖v * u‖ ^ 2
      ≤ (α + β) / π * Real.exp (-(α + β) * ‖z‖ ^ 2) *
          ((M * Real.exp (α / 2 * ‖z‖ ^ 2)) ^ 2 * ‖u‖ ^ 2) := by
        rw [norm_mul, mul_pow]
        gcongr
    _ = (α + β) / β * M ^ 2 *
          (β / π * (Real.exp (-(α + β) * ‖z‖ ^ 2) * Real.exp (α / 2 * ‖z‖ ^ 2) ^ 2) * ‖u‖ ^ 2) := by
        field_simp
    _ = _ := by rw [he]

/-- Multiplying by a continuous function of growth `M exp (α |z|² / 2)` maps the functions that are
square integrable against `fockMeasure β` to functions square integrable against
`fockMeasure (α + β)`. -/
theorem memLp_mul_fockMeasure {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β) {V U : ℂ → ℂ}
    (hV : Continuous V) (hU : Continuous U)
    (hVM : ∀ z, ‖V z‖ ≤ M * Real.exp (α / 2 * ‖z‖ ^ 2)) (hUL : MemLp U 2 (fockMeasure β)) :
    MemLp (V * U) 2 (fockMeasure (α + β)) := by
  rw [memLp_fockMeasure_iff (hV.mul hU)]
  set C := ENNReal.ofReal ((α + β) / β * M ^ 2)
  calc ∫⁻ z, ENNReal.ofReal ((α + β) / π * Real.exp (-(α + β) * ‖z‖ ^ 2)) * ‖(V * U) z‖ₑ ^ 2
      ≤ ∫⁻ z, C * (ENNReal.ofReal (β / π * Real.exp (-β * ‖z‖ ^ 2)) * ‖U z‖ₑ ^ 2) := by
        refine lintegral_mono fun z ↦ ?_
        simp only [Pi.mul_apply, C, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (fockWeight_mul_norm_sq_le hα hβ (hVM z))
    _ = C * ∫⁻ z, ENNReal.ofReal (β / π * Real.exp (-β * ‖z‖ ^ 2)) * ‖U z‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((memLp_fockMeasure_iff hU).mp hUL)

/-- Multiplying by a function of `F²_α` maps `𝒫ⁿ_β` into `𝒫ⁿ_{α + β}`. -/
theorem mul_mem_polyanalyticFockSpace {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {F U : ℂ → ℂ} (hF : F ∈ fockSpace α) (hU : U ∈ polyanalyticFockSpace n β) :
    F * U ∈ polyanalyticFockSpace n (α + β) := by
  refine ⟨?_, memLp_mul_fockMeasure hα hβ hF.1.continuous (continuous_of_isPolyanalytic hU.1)
    (norm_le_of_mem_fockSpace hα hF) hU.2⟩
  simpa using isPolyanalytic_mul (isPolyanalytic_one_iff.mpr hF.1) hU.1

end PhaseRetrieval
