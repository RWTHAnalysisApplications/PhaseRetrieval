/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Analysis.Complex.UniquenessSets
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The modified Weierstrass σ-function of a lattice

Every lattice `Γ ⊆ ℂ` of covolume `s` carries an entire function `S` with simple zeros exactly at
the points of `Γ` whose modulus, weighted by `exp (-π |z|² / (2 s))`, is `Γ`-periodic. We call
such a function a modified Weierstrass σ-function of `Γ` and construct one from the Jacobi theta
function. Every such function grows at most like `exp (π |z|² / (2 s))`, and away from `Γ` it is
at least of this size times the distance to `Γ`.
-/

open Real
open scoped ComplexConjugate ENNReal Pointwise

namespace PhaseRetrieval

/-! ### The Jacobi theta function -/

/-- The Jacobi theta function vanishes at the half period `(1 + τ) / 2`. -/
private lemma jacobiTheta₂_half_eq_zero (τ : ℂ) : jacobiTheta₂ ((1 + τ) / 2) τ = 0 := by
  set w := (1 + τ) / 2
  have h₁ : jacobiTheta₂ w τ = -jacobiTheta₂ (w - τ) τ := by
    have h := jacobiTheta₂_add_left' (w - τ) τ
    rw [sub_add_cancel, show τ + 2 * (w - τ) = 1 by simp only [w]; ring, mul_one,
      show Complex.exp (-π * Complex.I) = -1 by
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num] at h
    rw [h]
    ring
  have h₂ : jacobiTheta₂ (w - τ) τ = jacobiTheta₂ w τ := by
    rw [← jacobiTheta₂_neg_left, show -(w - τ) = (w - 1) by simp only [w]; ring,
      ← jacobiTheta₂_add_left (w - 1), sub_add_cancel]
  linear_combination (1 / 2 : ℂ) * h₁ - (1 / 2 : ℂ) * h₂

/-- The mean of the Jacobi theta function over a period is `1`, so it does not vanish
identically. -/
private lemma integral_jacobiTheta₂ {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ x in (0 : ℝ)..1, jacobiTheta₂ x τ = 1 := by
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (n : ℤ) (x : ℝ) ↦ jacobiTheta₂_term n x τ) (f := fun x : ℝ ↦ jacobiTheta₂ x τ)
    (μ := MeasureTheory.volume) (a := 0) (b := 1) (fun n _ ↦ ‖jacobiTheta₂_term n 0 τ‖)
    (fun n ↦ by
      refine Continuous.aestronglyMeasurable ?_
      unfold jacobiTheta₂_term
      fun_prop)
    (fun n ↦ MeasureTheory.ae_of_all _ fun x _ ↦ by
      rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term]
      simp)
    (MeasureTheory.ae_of_all _ fun _ _ ↦ ((summable_jacobiTheta₂_term_iff 0 τ).mpr hτ).norm)
    intervalIntegrable_const
    (MeasureTheory.ae_of_all _ fun x _ ↦ hasSum_jacobiTheta₂_term x hτ)
  refine hsum.unique ((hasSum_single 0 fun n hn ↦ ?_).trans_eq (by simp [jacobiTheta₂_term]))
  have hc : 2 * π * Complex.I * n ≠ 0 := by simp [hn, Real.pi_ne_zero, Complex.I_ne_zero]
  simp_rw [jacobiTheta₂_term, Complex.exp_add]
  rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show 2 * π * Complex.I * n = n * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

/-! ### Oriented bases of lattices in `ℂ` -/

/-- The covolume of a lattice in `ℂ` with basis `v₁, v₂` is `|Re v₁ Im v₂ - Im v₁ Re v₂|`. -/
private lemma covolume_eq_abs (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (b : Module.Basis (Fin 2) ℤ Γ) :
    ZLattice.covolume Γ =
      |(b 0 : ℂ).re * (b 1 : ℂ).im - (b 0 : ℂ).im * (b 1 : ℂ).re| := by
  set e : (Fin 2 → ℝ) ≃L[ℝ] ℂ := Complex.basisOneI.equivFun.symm.toContinuousLinearEquiv
  have he : MeasureTheory.MeasurePreserving e := Complex.volume_preserving_equiv_pi.symm
  rw [← ZLattice.covolume_comap Γ MeasureTheory.volume MeasureTheory.volume he,
    ZLattice.covolume_eq_det _ (b.ofZLatticeComap ℝ Γ e.toLinearEquiv)]
  have h (i : Fin 2) : ((b.ofZLatticeComap ℝ Γ e.toLinearEquiv i : _) : Fin 2 → ℝ) =
      ![((b i : Γ) : ℂ).re, ((b i : Γ) : ℂ).im] := by
    rw [Module.Basis.ofZLatticeComap_apply]
    simp [e]
  simp only [Matrix.det_fin_two, Matrix.of_apply, Function.comp_apply, h]
  simp

/-- Every lattice in `ℂ` has a basis `ω₁, ω₂` with `ω₂ / ω₁` in the upper half plane; its covolume
is `|ω₁|² Im (ω₂ / ω₁)`. -/
private lemma exists_basis (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    ∃ ω₁ ω₂ : ℂ, ω₁ ≠ 0 ∧ 0 < (ω₂ / ω₁).im ∧
      (∀ z, z ∈ Γ ↔ ∃ m n : ℤ, z = m * ω₁ + n * ω₂) ∧
        ZLattice.covolume Γ = ‖ω₁‖ ^ 2 * (ω₂ / ω₁).im := by
  have hrank : Module.finrank ℤ Γ = 2 := by
    rw [ZLattice.rank ℝ Γ, Complex.finrank_real_complex]
  set b := Module.finBasisOfFinrankEq ℤ Γ hrank
  set v₁ : ℂ := ((b 0 : Γ) : ℂ)
  set v₂ : ℂ := ((b 1 : Γ) : ℂ)
  have hb : ⇑(b.ofZLatticeBasis ℝ Γ) = ![v₁, v₂] := by
    ext i
    fin_cases i <;> simp [v₁, v₂, Module.Basis.ofZLatticeBasis_apply]
  have hli := (b.ofZLatticeBasis ℝ Γ).linearIndependent
  rw [hb] at hli
  have hv₁ : v₁ ≠ 0 := hli.ne_zero 0
  have hdet (v : ℂ) : ‖v₁‖ ^ 2 * (v / v₁).im = v₁.re * v.im - v₁.im * v.re := by
    have hn : Complex.normSq v₁ ≠ 0 := (Complex.normSq_pos.mpr hv₁).ne'
    rw [Complex.sq_norm, Complex.div_im]
    field_simp
  have him : (v₂ / v₁).im ≠ 0 := by
    intro h
    refine (LinearIndependent.pair_iff' hv₁).mp hli (v₂ / v₁).re ?_
    rw [Complex.real_smul]
    conv_rhs => rw [← div_mul_cancel₀ v₂ hv₁]
    congr 1
    exact Complex.ext (by simp) (by simp [h])
  have hmem (z : ℂ) : z ∈ Γ ↔ ∃ m n : ℤ, z = m * v₁ + n * v₂ := by
    constructor
    · intro hz
      refine ⟨b.repr ⟨z, hz⟩ 0, b.repr ⟨z, hz⟩ 1, ?_⟩
      have h := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
        zsmul_eq_mul] at h
      exact h.symm
    · rintro ⟨m, n, rfl⟩
      exact Γ.add_mem (by simpa [zsmul_eq_mul] using Γ.smul_mem m (b 0).2)
        (by simpa [zsmul_eq_mul] using Γ.smul_mem n (b 1).2)
  have hcov := covolume_eq_abs Γ b
  rcases him.lt_or_gt with hneg | hpos
  · refine ⟨v₁, -v₂, hv₁, by simpa [neg_div] using hneg, fun z ↦ ?_, ?_⟩
    · rw [hmem]
      constructor
      · rintro ⟨m, n, rfl⟩
        exact ⟨m, -n, by push_cast; ring⟩
      · rintro ⟨m, n, rfl⟩
        exact ⟨m, -n, by push_cast; ring⟩
    · rw [hdet, hcov, abs_of_neg (by
        rw [← hdet]
        exact mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hv₁) 2) hneg)]
      simp only [Complex.neg_im, Complex.neg_re]
      ring
  · refine ⟨v₁, v₂, hv₁, hpos, hmem, ?_⟩
    rw [hdet, hcov, abs_of_pos (by rw [← hdet]; positivity)]

/-! ### Periodic functions -/

/-- Every point of `ℂ` lies in a fixed compact set after a translation by a lattice vector. -/
private lemma exists_isCompact_sub_mem (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] : ∃ K : Set ℂ, IsCompact K ∧ ∀ z, ∃ γ ∈ Γ, z - γ ∈ K := by
  set b := (Module.Free.chooseBasis ℤ Γ).ofZLatticeBasis ℝ Γ
  refine ⟨closure (ZSpan.fundamentalDomain b),
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure, fun z ↦ ⟨ZSpan.floor b z, ?_, ?_⟩⟩
  · exact (SetLike.ext_iff.mp (Module.Basis.ofZLatticeBasis_span ℝ Γ
      (Module.Free.chooseBasis ℤ Γ)) _).mp (ZSpan.floor b z).2
  · exact subset_closure (ZSpan.fract_mem_fundamentalDomain b z)

/-- A continuous `Γ`-periodic function is bounded above. -/
private lemma exists_le_of_periodic {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {Q : ℂ → ℝ} (hQ : Continuous Q) (hper : ∀ γ ∈ Γ, ∀ z, Q (z + γ) = Q z) :
    ∃ M, ∀ z, Q z ≤ M := by
  obtain ⟨K, hK, hsub⟩ := exists_isCompact_sub_mem Γ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hQ.continuousOn
  refine ⟨M, fun z ↦ ?_⟩
  obtain ⟨γ, hγ, hzγ⟩ := hsub z
  rw [← sub_add_cancel z γ, hper γ hγ]
  exact (le_abs_self _).trans (by simpa using hM _ hzγ)

/-! ### The construction from the Jacobi theta function -/

/-- The modified σ-function of the lattice `ω₁ ℤ + τ ω₁ ℤ`: the Jacobi theta function shifted to
vanish at `0`, rescaled by `ω₁` and multiplied by a Gaussian factor. -/
private noncomputable def thetaSigma (ω₁ τ z : ℂ) : ℂ :=
  jacobiTheta₂ (z / ω₁ + (1 + τ) / 2) τ *
    Complex.exp (((π / (2 * τ.im) : ℝ) : ℂ) * (z / ω₁ + (1 + τ) / 2) ^ 2 -
      ((π / τ.im : ℝ) : ℂ) * (z / ω₁) * conj ((1 + τ) / 2))

/-- The weighted modulus of `θ`, which is periodic under `u ↦ u + 1` and `u ↦ u + τ`. -/
private noncomputable def thetaWeight (τ u : ℂ) : ℝ :=
  ‖jacobiTheta₂ u τ‖ * Real.exp (-π * u.im ^ 2 / τ.im)

private lemma thetaWeight_add_one (τ u : ℂ) : thetaWeight τ (u + 1) = thetaWeight τ u := by
  simp [thetaWeight, jacobiTheta₂_add_left]

private lemma thetaWeight_add_self {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    thetaWeight τ (u + τ) = thetaWeight τ u := by
  rw [thetaWeight, thetaWeight, jacobiTheta₂_add_left', norm_mul, Complex.norm_exp, mul_assoc,
    mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_im, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  ring

/-- The weighted modulus of `thetaSigma` in terms of `thetaWeight`. -/
private lemma norm_thetaSigma_mul_exp {ω₁ τ : ℂ} (hω₁ : ω₁ ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    ‖thetaSigma ω₁ τ z‖ * Real.exp (-π / (2 * (‖ω₁‖ ^ 2 * τ.im)) * ‖z‖ ^ 2) =
      thetaWeight τ (z / ω₁ + (1 + τ) / 2) *
        Real.exp (π * ‖(1 + τ) / 2‖ ^ 2 / (2 * τ.im)) := by
  rw [thetaSigma, thetaWeight, norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add,
    mul_assoc ‖jacobiTheta₂ _ τ‖, ← Real.exp_add]
  set v := z / ω₁
  set w := (1 + τ) / 2
  have hz : ‖z‖ ^ 2 = ‖ω₁‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [show z = v * ω₁ by simp [v, div_mul_cancel₀ _ hω₁], norm_mul]
    ring
  have hre : (((π / (2 * τ.im) : ℝ) : ℂ) * (v + w) ^ 2 - ((π / τ.im : ℝ) : ℂ) * v * conj w).re =
      π / (2 * τ.im) * ((v.re + w.re) ^ 2 - (v.im + w.im) ^ 2) -
        π / τ.im * (v.re * w.re + v.im * w.im) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, pow_two, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  have hω : ‖ω₁‖ ≠ 0 := norm_ne_zero_iff.mpr hω₁
  rw [hz]
  congr 2
  rw [hre, Complex.sq_norm v, Complex.sq_norm w, Complex.normSq_apply, Complex.normSq_apply,
    Complex.add_im]
  field_simp
  ring

/-- The quasi-periods of `S`: the translations `c` with `S (z + c) = exp (a z + b) S z`. -/
private def quasiPeriods (S : ℂ → ℂ) : AddSubgroup ℂ where
  carrier := {c | ∃ a b : ℂ, ∀ z, S (z + c) = Complex.exp (a * z + b) * S z}
  zero_mem' := ⟨0, 0, fun z ↦ by simp⟩
  add_mem' := by
    rintro c d ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine ⟨a + a', a' * c + b + b', fun z ↦ ?_⟩
    rw [← add_assoc, h', h, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  neg_mem' := by
    rintro c ⟨a, b, h⟩
    refine ⟨-a, a * c - b, fun z ↦ ?_⟩
    have hz := h (z + -c)
    rw [neg_add_cancel_right] at hz
    rw [hz, ← mul_assoc, ← Complex.exp_add,
      show -a * z + (a * c - b) + (a * (z + -c) + b) = 0 by ring, Complex.exp_zero, one_mul]

private lemma differentiable_thetaSigma (ω₁ : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (thetaSigma ω₁ τ) := by
  intro z
  unfold thetaSigma
  refine DifferentiableAt.mul ?_ (by fun_prop)
  exact (differentiableAt_jacobiTheta₂_fst _ hτ).comp z
    ((differentiableAt_id.div_const ω₁).add_const _)

private lemma mem_quasiPeriods_thetaSigma_one {ω₁ : ℂ} (hω₁ : ω₁ ≠ 0) (τ : ℂ) :
    ω₁ ∈ quasiPeriods (thetaSigma ω₁ τ) := by
  set c₁ : ℂ := ((π / (2 * τ.im) : ℝ) : ℂ)
  set c₂ : ℂ := ((π / τ.im : ℝ) : ℂ)
  set w := (1 + τ) / 2
  refine ⟨2 * c₁ / ω₁, c₁ * (2 * w + 1) - c₂ * conj w, fun z ↦ ?_⟩
  have h₁ : (z + ω₁) / ω₁ = z / ω₁ + 1 := by rw [add_div, div_self hω₁]
  simp only [thetaSigma]
  rw [h₁, show z / ω₁ + 1 + (1 + τ) / 2 = z / ω₁ + (1 + τ) / 2 + 1 by ring,
    jacobiTheta₂_add_left, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

private lemma mem_quasiPeriods_thetaSigma_mul {ω₁ : ℂ} (hω₁ : ω₁ ≠ 0) (τ : ℂ) :
    τ * ω₁ ∈ quasiPeriods (thetaSigma ω₁ τ) := by
  set c₁ : ℂ := ((π / (2 * τ.im) : ℝ) : ℂ)
  set c₂ : ℂ := ((π / τ.im : ℝ) : ℂ)
  set w := (1 + τ) / 2
  refine ⟨(2 * c₁ * τ - 2 * π * Complex.I) / ω₁,
    -π * Complex.I * (τ + 2 * w) + c₁ * (2 * w * τ + τ ^ 2) - c₂ * τ * conj w, fun z ↦ ?_⟩
  have h₁ : (z + τ * ω₁) / ω₁ = z / ω₁ + τ := by
    rw [add_div, mul_div_cancel_right₀ _ hω₁]
  simp only [thetaSigma]
  rw [h₁, show z / ω₁ + τ + (1 + τ) / 2 = z / ω₁ + (1 + τ) / 2 + τ by ring,
    jacobiTheta₂_add_left', mul_assoc, mul_left_comm (Complex.exp _), ← Complex.exp_add,
    mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

private lemma eq_zero_iff_of_mem_quasiPeriods {S : ℂ → ℂ} {c : ℂ} (hc : c ∈ quasiPeriods S)
    (z : ℂ) : S (z + c) = 0 ↔ S z = 0 := by
  obtain ⟨a, b, h⟩ := hc
  rw [h, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]

private lemma deriv_eq_of_mem_quasiPeriods {S : ℂ → ℂ} (hS : Differentiable ℂ S) {c : ℂ}
    (hc : c ∈ quasiPeriods S) (h₀ : S 0 = 0) : ∃ b, deriv S c = Complex.exp b * deriv S 0 := by
  obtain ⟨a, b, h⟩ := hc
  refine ⟨b, ?_⟩
  have hd : HasDerivAt (fun z ↦ Complex.exp (a * z + b) * S z)
      (Complex.exp (a * 0 + b) * (a * 1) * S 0 + Complex.exp (a * 0 + b) * deriv S 0) 0 :=
    (((hasDerivAt_id 0).const_mul a).add_const b).cexp.mul (hS 0).hasDerivAt
  rw [← zero_add c, ← deriv_comp_add_const, show (fun z ↦ S (z + c)) = _ from funext h, hd.deriv,
    h₀]
  simp

private lemma liminf_add_le_liminf {u v : ℝ → ℝ≥0∞} :
    Filter.liminf u Filter.atTop + Filter.liminf v Filter.atTop ≤
      Filter.liminf (u + v) Filter.atTop := by
  rcases eq_or_ne (Filter.liminf u Filter.atTop) 0 with hu | hu
  · rw [hu, zero_add]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun r ↦ le_add_self)
  rcases eq_or_ne (Filter.liminf v Filter.atTop) 0 with hv | hv
  · rw [hv, add_zero]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun r ↦ le_self_add)
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_lt_add_of_lt_add hc hu hv
  refine hab.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [Filter.eventually_lt_of_lt_liminf ha, Filter.eventually_lt_of_lt_liminf hb]
    with r h₁ h₂
  exact add_le_add h₁.le h₂.le

/-- The lower density of a disjoint union is at least the sum of the lower densities. -/
private lemma lowerDensity_add_le_lowerDensity_union {A B : Set ℂ} (hAB : Disjoint A B) :
    lowerDensity A + lowerDensity B ≤ lowerDensity (A ∪ B) := by
  refine liminf_add_le_liminf.trans (Filter.liminf_le_liminf (Filter.Eventually.of_forall
    fun r ↦ le_of_eq ?_))
  rw [Pi.add_apply, ← ENNReal.add_div, Set.union_inter_distrib_right,
    Set.encard_union_eq (hAB.mono Set.inter_subset_left Set.inter_subset_left),
    ENat.toENNReal_add]

/-- A function with continuous `Γ`-periodic weighted modulus grows at most like
`exp (π |z|² / (2 s))`. -/
private lemma norm_le_of_periodic {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {S : ℂ → ℂ} (hS : Continuous S)
    (hper : ∀ γ ∈ Γ, ∀ z, ‖S (z + γ)‖ * Real.exp (-π / (2 * ZLattice.covolume Γ) * ‖z + γ‖ ^ 2) =
      ‖S z‖ * Real.exp (-π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2)) :
    ∃ C, ∀ z, ‖S z‖ ≤ C * Real.exp (π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2) := by
  have hQ : Continuous fun z ↦ ‖S z‖ * Real.exp (-π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2) :=
    hS.norm.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  obtain ⟨M, hM⟩ := exists_le_of_periodic hQ fun γ hγ z ↦ hper γ hγ z
  refine ⟨M, fun z ↦ ?_⟩
  calc ‖S z‖ = ‖S z‖ * Real.exp (-π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2) *
        Real.exp (π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, neg_div, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := by gcongr; exact hM z

/-- `S` is a modified Weierstrass σ-function of the lattice `Γ`: an entire function with simple
zeros exactly at the points of `Γ` whose modulus, weighted by `exp (-π |z|² / (2 s))` with `s` the
covolume of `Γ`, is `Γ`-periodic. -/
@[nolint unusedArguments]
def is_modified_sigma (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (S : ℂ → ℂ) : Prop :=
  -- The lattice assumption is unused in the body: it ensures that the covolume of `Γ` is
  -- meaningful.
  Differentiable ℂ S ∧ (∀ z, S z = 0 ↔ z ∈ Γ) ∧ (∀ γ ∈ Γ, analyticOrderAt S γ = 1) ∧
    ∀ γ ∈ Γ, ∀ z, ‖S (z + γ)‖ * Real.exp (-π / (2 * ZLattice.covolume Γ) * ‖z + γ‖ ^ 2) =
      ‖S z‖ * Real.exp (-π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2)

private lemma norm_thetaSigma_mul_exp_add {ω₁ τ : ℂ} (hω₁ : ω₁ ≠ 0) (hτ : 0 < τ.im) (m n : ℤ)
    (z : ℂ) :
    ‖thetaSigma ω₁ τ (z + (m * ω₁ + n * (τ * ω₁)))‖ *
        Real.exp (-π / (2 * (‖ω₁‖ ^ 2 * τ.im)) * ‖z + (m * ω₁ + n * (τ * ω₁))‖ ^ 2) =
      ‖thetaSigma ω₁ τ z‖ * Real.exp (-π / (2 * (‖ω₁‖ ^ 2 * τ.im)) * ‖z‖ ^ 2) := by
  rw [norm_thetaSigma_mul_exp hω₁ hτ, norm_thetaSigma_mul_exp hω₁ hτ]
  congr 1
  have hP : Function.Periodic (thetaWeight τ) ((m : ℂ) * 1 + n * τ) :=
    ((show Function.Periodic (thetaWeight τ) 1 from thetaWeight_add_one τ).int_mul m).add_period
      ((show Function.Periodic (thetaWeight τ) τ from thetaWeight_add_self hτ).int_mul n)
  rw [show (z + (m * ω₁ + n * (τ * ω₁))) / ω₁ + (1 + τ) / 2 =
    z / ω₁ + (1 + τ) / 2 + ((m : ℂ) * 1 + n * τ) by field_simp; ring]
  exact hP _

private lemma thetaSigma_ne_zero {ω₁ τ : ℂ} (hω₁ : ω₁ ≠ 0) (hτ : 0 < τ.im) :
    thetaSigma ω₁ τ ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, jacobiTheta₂ x τ ≠ 0 := by
    by_contra! h
    have := integral_jacobiTheta₂ hτ
    simp [h] at this
  intro hS0
  apply hx
  have := congrFun hS0 ((x - (1 + τ) / 2) * ω₁)
  simp only [thetaSigma, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero, or_false] at this
  rwa [mul_div_cancel_right₀ _ hω₁, sub_add_cancel] at this

private lemma ofReal_lt_two_mul_lowerDensity (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] :
    ENNReal.ofReal (π / ZLattice.covolume Γ / π) < 2 * lowerDensity (Γ : Set ℂ) := by
  have hs : 0 < ZLattice.covolume Γ := ZLattice.covolume_pos Γ MeasureTheory.volume
  have h : π / ZLattice.covolume Γ / π = (ZLattice.covolume Γ)⁻¹ := by field_simp
  rw [h, lowerDensity_zlattice, two_mul]
  exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (by simpa using hs)

/-- A nonzero function of growth `exp (π |z|² / (2 s))` that vanishes at `0` and has every point
of `Γ` as a quasi-period vanishes exactly on `Γ`: an additional zero would produce a zero set of
density `2 / s`. -/
private lemma eq_zero_iff_mem_of_quasiPeriods {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {S : ℂ → ℂ} (hgrowth : S ∈ entireGaussianGrowth (π / ZLattice.covolume Γ))
    (hS₀ : S ≠ 0) (hq : ∀ γ ∈ Γ, γ ∈ quasiPeriods S) (h₀ : S 0 = 0) (z : ℂ) :
    S z = 0 ↔ z ∈ Γ := by
  have hzero (γ : ℂ) (hγ : γ ∈ Γ) : S γ = 0 := by
    simpa using (eq_zero_iff_of_mem_quasiPeriods (hq γ hγ) 0).mpr h₀
  refine ⟨fun hz ↦ ?_, hzero z⟩
  by_contra hzΓ
  have hdisj : Disjoint (Γ : Set ℂ) (z +ᵥ (Γ : Set ℂ)) := by
    refine Set.disjoint_left.mpr fun x hx hx' ↦ hzΓ ?_
    obtain ⟨γ, hγ, rfl⟩ := hx'
    simpa using Γ.sub_mem hx hγ
  refine hS₀ (is_uniqueness_set_entireGaussianGrowth_of_lt_lowerDensity
    (Z := (Γ : Set ℂ) ∪ (z +ᵥ (Γ : Set ℂ))) ?_ S hgrowth ?_)
  · refine (ofReal_lt_two_mul_lowerDensity Γ).trans_le ?_
    rw [two_mul]
    nth_rw 2 [← lowerDensity_vadd z]
    exact lowerDensity_add_le_lowerDensity_union hdisj
  · rintro x (hx | ⟨γ, hγ, rfl⟩)
    · exact hzero x hx
    · exact (eq_zero_iff_of_mem_quasiPeriods (hq γ hγ) z).mpr hz

/-- Under the assumptions of `eq_zero_iff_mem_of_quasiPeriods`, the zero at `0` is simple: a double
zero at every point of `Γ` would produce a zero set of density `2 / s`. -/
private lemma deriv_ne_zero_of_quasiPeriods {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] {S : ℂ → ℂ} (hgrowth : S ∈ entireGaussianGrowth (π / ZLattice.covolume Γ))
    (hS₀ : S ≠ 0) (hq : ∀ γ ∈ Γ, γ ∈ quasiPeriods S) (h₀ : S 0 = 0) : deriv S 0 ≠ 0 := by
  intro hd
  refine hS₀ (eq_zero_of_le_analyticOrderAt_of_lt_lowerDensity hgrowth (Z := Γ) (k := 2)
    (fun γ hγ ↦ ?_) (by exact_mod_cast ofReal_lt_two_mul_lowerDensity Γ))
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hgrowth.1.analyticAt γ)]
  intro i hi
  interval_cases i
  · simpa using (eq_zero_iff_of_mem_quasiPeriods (hq γ hγ) 0).mpr h₀
  · obtain ⟨b, hb⟩ := deriv_eq_of_mem_quasiPeriods hgrowth.1 (hq γ hγ) h₀
    simp [iteratedDeriv_one, hb, hd]

/-- Every lattice in `ℂ` has a modified Weierstrass σ-function. -/
theorem exists_is_modified_sigma (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    ∃ S, is_modified_sigma Γ S := by
  obtain ⟨ω₁, ω₂, hω₁, hτ, hmem, hcov⟩ := exists_basis Γ
  set τ := ω₂ / ω₁
  have hω₂ : ω₂ = τ * ω₁ := (div_mul_cancel₀ ω₂ hω₁).symm
  set S := thetaSigma ω₁ τ
  have hS : Differentiable ℂ S := differentiable_thetaSigma ω₁ hτ
  have hq (γ : ℂ) (hγ : γ ∈ Γ) : γ ∈ quasiPeriods S := by
    obtain ⟨m, n, rfl⟩ := (hmem γ).mp hγ
    rw [hω₂, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (zsmul_mem (mem_quasiPeriods_thetaSigma_one hω₁ τ) m)
      (zsmul_mem (mem_quasiPeriods_thetaSigma_mul hω₁ τ) n)
  have hper (γ : ℂ) (hγ : γ ∈ Γ) (z : ℂ) :
      ‖S (z + γ)‖ * Real.exp (-π / (2 * ZLattice.covolume Γ) * ‖z + γ‖ ^ 2) =
        ‖S z‖ * Real.exp (-π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2) := by
    obtain ⟨m, n, rfl⟩ := (hmem γ).mp hγ
    rw [hcov, hω₂]
    exact norm_thetaSigma_mul_exp_add hω₁ hτ m n z
  have h₀ : S 0 = 0 := by
    simp only [S, thetaSigma, zero_div, zero_add, jacobiTheta₂_half_eq_zero, zero_mul]
  have hgrowth : S ∈ entireGaussianGrowth (π / ZLattice.covolume Γ) := by
    obtain ⟨C, hC⟩ := norm_le_of_periodic hS.continuous hper
    exact ⟨hS, C, fun z ↦ by rw [div_div, mul_comm _ (2 : ℝ)]; exact hC z⟩
  have hS₀ := thetaSigma_ne_zero hω₁ hτ
  have hd₀ := deriv_ne_zero_of_quasiPeriods hgrowth hS₀ hq h₀
  refine ⟨S, hS, eq_zero_iff_mem_of_quasiPeriods hgrowth hS₀ hq h₀, fun γ hγ ↦ ?_, hper⟩
  obtain ⟨b, hb⟩ := deriv_eq_of_mem_quasiPeriods hS (hq γ hγ) h₀
  exact (hS.analyticAt γ).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    ((eq_zero_iff_mem_of_quasiPeriods hgrowth hS₀ hq h₀ γ).mpr hγ)
    (by rw [hb]; exact mul_ne_zero (Complex.exp_ne_zero _) hd₀)

/-- A modified σ-function of `Γ` grows at most like `exp (π |z|² / (2 s))`. -/
theorem norm_le_of_is_modified_sigma {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {S : ℂ → ℂ} (hS : is_modified_sigma Γ S) :
    ∃ C, ∀ z, ‖S z‖ ≤ C * Real.exp (π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2) :=
  norm_le_of_periodic hS.1.continuous hS.2.2.2

private lemma infDist_add_mem {Γ : Submodule ℤ ℂ} {γ : ℂ} (hγ : γ ∈ Γ) (z : ℂ) :
    Metric.infDist (z + γ) (Γ : Set ℂ) = Metric.infDist z Γ := by
  have himg : (IsometryEquiv.addRight γ) '' (Γ : Set ℂ) = Γ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Γ.add_mem hy hγ
    · intro hx
      exact ⟨x - γ, Γ.sub_mem hx hγ, sub_add_cancel x γ⟩
  calc Metric.infDist (z + γ) (Γ : Set ℂ)
      = Metric.infDist (IsometryEquiv.addRight γ z)
          ((IsometryEquiv.addRight γ) '' (Γ : Set ℂ)) := by
        rw [himg]
        rfl
    _ = Metric.infDist z Γ := Metric.infDist_image (IsometryEquiv.addRight γ).isometry

/-- Near every point, a modified σ-function is bounded below by a multiple of the distance to the
lattice, up to the Gaussian weight. -/
private lemma exists_local_lower_bound {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {S : ℂ → ℂ} (hS : is_modified_sigma Γ S) (x : ℂ) :
    ∃ ε > 0, ∃ c > 0, ∀ z ∈ Metric.ball x ε, c * min 1 (Metric.infDist z Γ) ≤
      ‖S z‖ * Real.exp (-π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2) := by
  obtain ⟨hd, hzeros, horder, -⟩ := hS
  set a := -π / (2 * ZLattice.covolume Γ)
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos)
    (by positivity [ZLattice.covolume_pos Γ MeasureTheory.volume])
  by_cases hx : S x = 0
  · -- At a lattice point, `S` has a simple zero.
    obtain ⟨g, hg, hgx, hSg⟩ := ((hd.analyticAt x).analyticOrderAt_eq_natCast (n := 1)).mp
      (by exact_mod_cast horder x ((hzeros x).mp hx))
    have hgx' : 0 < ‖g x‖ := norm_pos_iff.mpr hgx
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hSg.and
      ((hg.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hgx'))).and
        (Metric.ball_mem_nhds x one_pos)))
    refine ⟨ε, hε, ‖g x‖ / 2 * Real.exp (a * (‖x‖ + 1) ^ 2), by positivity, fun z hz ↦ ?_⟩
    obtain ⟨hSz, hgz, hz1⟩ := hball z hz
    rw [dist_eq_norm] at hz1
    have hdist : min 1 (Metric.infDist z Γ) ≤ ‖z - x‖ :=
      (min_le_right _ _).trans ((Metric.infDist_le_dist_of_mem ((hzeros x).mp hx)).trans
        (dist_eq_norm z x).le)
    have hexp : Real.exp (a * (‖x‖ + 1) ^ 2) ≤ Real.exp (a * ‖z‖ ^ 2) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ ha.le)
      have : ‖z‖ ≤ ‖x‖ + 1 := by linarith [norm_le_norm_add_norm_sub' z x]
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [hSz, pow_one, norm_smul]
    calc ‖g x‖ / 2 * Real.exp (a * (‖x‖ + 1) ^ 2) * min 1 (Metric.infDist z Γ)
        ≤ ‖g x‖ / 2 * Real.exp (a * (‖x‖ + 1) ^ 2) * ‖z - x‖ := by gcongr
      _ = ‖z - x‖ * (‖g x‖ / 2) * Real.exp (a * (‖x‖ + 1) ^ 2) := by ring
      _ ≤ ‖z - x‖ * ‖g z‖ * Real.exp (a * ‖z‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgz.le (norm_nonneg _)) hexp (by positivity)
            (by positivity)
  · -- Away from the lattice, the weighted modulus is bounded below by continuity.
    set Q := fun z ↦ ‖S z‖ * Real.exp (a * ‖z‖ ^ 2)
    have hQ : Continuous Q := hd.continuous.norm.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
    have hQx : 0 < Q x := mul_pos (norm_pos_iff.mpr hx) (Real.exp_pos _)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (hQ.continuousAt.eventually (lt_mem_nhds (half_lt_self hQx)))
    refine ⟨ε, hε, Q x / 2, by positivity, fun z hz ↦ ?_⟩
    calc Q x / 2 * min 1 (Metric.infDist z Γ) ≤ Q x / 2 * 1 := by
          gcongr
          exact min_le_left _ _
      _ ≤ Q z := by rw [mul_one]; exact (hball z hz).le

/-- A modified σ-function `S` of `Γ` satisfies
`c * min 1 (dist z Γ) * exp (π |z|² / (2 s)) ≤ |S z|` for some `c > 0` and all `z`, where `s` is
the covolume of `Γ`. -/
theorem le_norm_of_is_modified_sigma {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {S : ℂ → ℂ} (hS : is_modified_sigma Γ S) :
    ∃ c > 0, ∀ z, c * min 1 (Metric.infDist z Γ) *
      Real.exp (π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2) ≤ ‖S z‖ := by
  obtain ⟨K, hK, hsub⟩ := exists_isCompact_sub_mem Γ
  choose ε hε c hc hloc using exists_local_lower_bound hS
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x ↦ Metric.ball x (ε x))
    (fun _ ↦ Metric.isOpen_ball) fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hε z)⟩
  rcases t.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨γ, -, hγK⟩ := hsub 0
    simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.mem_empty_iff_false] using ht hγK
  refine ⟨t.inf' hne c, (Finset.lt_inf'_iff hne).mpr fun x _ ↦ hc x, fun z ↦ ?_⟩
  obtain ⟨γ, hγ, hzK⟩ := hsub z
  obtain ⟨x, hxt, hzx⟩ : ∃ x ∈ t, z - γ ∈ Metric.ball x (ε x) := by
    simpa only [Set.mem_iUnion, exists_prop] using ht hzK
  have h := hloc x (z - γ) hzx
  have hQ := hS.2.2.2 γ hγ (z - γ)
  have hdz := infDist_add_mem hγ (z - γ)
  rw [sub_add_cancel] at hQ hdz
  rw [← hQ, ← hdz] at h
  have hc₀ : t.inf' hne c ≤ c x := Finset.inf'_le c hxt
  have hmin : 0 ≤ min 1 (Metric.infDist z (Γ : Set ℂ)) := le_min zero_le_one Metric.infDist_nonneg
  have h' := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc₀ hmin).trans h)
    (Real.exp_pos (π / (2 * ZLattice.covolume Γ) * ‖z‖ ^ 2)).le
  rwa [mul_assoc ‖S z‖, ← Real.exp_add, neg_div, neg_mul, neg_add_cancel, Real.exp_zero,
    mul_one] at h'

end PhaseRetrieval
