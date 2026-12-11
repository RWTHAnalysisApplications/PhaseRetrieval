/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Euclidean renorming in dimension two

Every two-dimensional real or complex normed space admits an equivalent Hilbert norm with
distortion at most `√2`, realized by a continuous linear equivalence to Euclidean space.
-/

open Module Real

open scoped InnerProductSpace

namespace PhaseRetrieval

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_comp_conjugate_diagonal_le_one
    (C : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] E)
    (b : OrthonormalBasis (Fin 2) 𝕜 (EuclideanSpace 𝕜 (Fin 2)))
    (R ε a c : ℝ) (hC : ‖C‖ ≤ 1) (hR_pos : 0 < R) (hε_pos : 0 < ε)
    (ha_pos : 0 < a) (hc_pos : 0 < c)
    (ha_sq : a ^ 2 = 1 + ε * (R ^ 2 - 1)) (hc_sq : c ^ 2 = 1 - ε)
    (hp : ‖C (((R : ℝ) : 𝕜) • b 0)‖ ≤ 1) :
    let D₀ := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜))
      (Matrix.diagonal (fun i ↦ if i = 0 then (a : 𝕜) else (c : 𝕜)))
    ‖C.comp (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (D₀.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap))‖ ≤ 1 := by
  let d : Fin 2 → 𝕜 := fun i ↦ if i = 0 then (a : 𝕜) else (c : 𝕜)
  let D₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜)) (Matrix.diagonal d)
  let D : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (D₀.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  change ‖C.comp D‖ ≤ 1
  let C₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] E :=
    C.comp b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hC₀ : ‖C₀‖ ≤ 1 := by
    apply C₀.opNorm_le_bound (by norm_num)
    intro z
    calc
      ‖C₀ z‖ ≤ ‖C‖ * ‖b.repr.symm z‖ := C.le_opNorm _
      _ = ‖C‖ * ‖z‖ := by rw [b.repr.symm.norm_map]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg z)
      _ = 1 * ‖z‖ := rfl
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  have hp₀ : ‖C₀ (((R : ℝ) : 𝕜) • e₁)‖ ≤ 1 := by
    simpa [C₀, e₁] using hp
  have hdiag (q : EuclideanSpace 𝕜 (Fin 2)) (hq : ‖q‖ ≤ 1)
      (hq₀ : R * ‖q 0‖ ≤ 1) : ‖D₀ q‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    have hq_sq : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
    have hq₀_sq : R ^ 2 * ‖q 0‖ ^ 2 ≤ 1 := by
      have hsquare := (sq_le_sq₀ (mul_nonneg hR_pos.le (norm_nonneg (q 0)))
        (by norm_num)).2 hq₀
      nlinarith
    rw [EuclideanSpace.norm_sq_eq] at hq_sq ⊢
    simp only [D₀, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, norm_mul, d,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, RCLike.norm_ofReal,
      abs_of_pos ha_pos] at hq_sq ⊢
    simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), RCLike.norm_ofReal,
      abs_of_pos hc_pos] at ⊢
    change (a * ‖q 0‖) ^ 2 + (c * ‖q 1‖) ^ 2 ≤ 1 ^ 2
    rw [mul_pow, mul_pow, ha_sq, hc_sq]
    nlinarith [mul_nonneg hε_pos.le
      (sq_nonneg ‖q 1‖)]
  apply (C.comp D).opNorm_le_bound (by norm_num)
  intro y
  let x := b.repr y
  change ‖C₀ (D₀ x)‖ ≤ 1 * ‖y‖
  rw [one_mul, ← b.repr.norm_map y]
  obtain ⟨f, hf, hfy⟩ := exists_dual_vector'' 𝕜 (C₀ (D₀ x))
  let q : EuclideanSpace 𝕜 (Fin 2) :=
    (InnerProductSpace.toDual 𝕜 (EuclideanSpace 𝕜 (Fin 2))).symm (f.comp C₀)
  have hq : ‖q‖ ≤ 1 := by
    calc
      ‖q‖ = ‖f.comp C₀‖ := by simp [q]
      _ ≤ ‖f‖ * ‖C₀‖ := f.opNorm_comp_le _
      _ ≤ 1 := by nlinarith [norm_nonneg f, norm_nonneg C₀]
  have hq₀ : R * ‖q 0‖ ≤ 1 := by
    calc
      R * ‖q 0‖ = ‖⟪q, ((R : ℝ) : 𝕜) • e₁⟫_𝕜‖ := by
        rw [inner_smul_right, norm_mul, RCLike.norm_ofReal, abs_of_pos hR_pos]
        simp only [e₁, EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj]
      _ = ‖f (C₀ (((R : ℝ) : 𝕜) • e₁))‖ := by
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
      _ ≤ ‖f‖ * ‖C₀ (((R : ℝ) : 𝕜) • e₁)‖ := f.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul hf hp₀ (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hD₀q := hdiag q hq hq₀
  calc
    ‖C₀ (D₀ x)‖ = ‖f (C₀ (D₀ x))‖ := by rw [hfy]; simp
    _ = ‖⟪q, D₀ x⟫_𝕜‖ := by
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    _ = ‖⟪D₀ q, x⟫_𝕜‖ := by
      congr 1
      simp [D₀, d, PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM,
        Matrix.mulVec_diagonal, Fin.sum_univ_two, mul_comm]
      ring
    _ ≤ ‖D₀ q‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hD₀q (norm_nonneg x)
    _ = ‖x‖ := one_mul _

private lemma norm_det_conjugate_diagonal
    (b : OrthonormalBasis (Fin 2) 𝕜 (EuclideanSpace 𝕜 (Fin 2)))
    (a c : ℝ) (ha_pos : 0 < a) (hc_pos : 0 < c) :
    let D₀ := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜))
      (Matrix.diagonal (fun i ↦ if i = 0 then (a : 𝕜) else (c : 𝕜)))
    ‖(b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (D₀.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)).det‖ = a * c := by
  let d : Fin 2 → 𝕜 := fun i ↦ if i = 0 then (a : 𝕜) else (c : 𝕜)
  let D₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜)) (Matrix.diagonal d)
  let D : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (D₀.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  change ‖D.det‖ = a * c
  have hbdet :
      b.repr.symm.toLinearEquiv.toLinearMap.det * b.repr.toLinearEquiv.toLinearMap.det = 1 := by
    have hid :
        LinearMap.det (LinearMap.id : EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜]
          EuclideanSpace 𝕜 (Fin 2)) = 1 := LinearMap.det_id
    rw [← LinearMap.det_comp, ← hid]
    congr 1
    ext x
    simp
  have hDdet_eq : D.det = D₀.det := by
    simp only [D, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    calc
      b.repr.symm.toLinearEquiv.toLinearMap.det *
          (D₀.det * b.repr.toLinearEquiv.toLinearMap.det) =
          D₀.det * (b.repr.symm.toLinearEquiv.toLinearMap.det *
            b.repr.toLinearEquiv.toLinearMap.det) := by ring
      _ = D₀.det := by rw [hbdet, mul_one]
  have hD₀det : D₀.det = ((a : ℝ) : 𝕜) * ((c : ℝ) : 𝕜) := by
    change LinearMap.det D₀.toLinearMap = ((a : ℝ) : 𝕜) * ((c : ℝ) : 𝕜)
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) 𝕜).toBasis]
    simp [D₀, d, Matrix.toEuclideanCLM]
  simp only [hDdet_eq, hD₀det, norm_mul, RCLike.norm_ofReal,
    abs_of_pos ha_pos, abs_of_pos hc_pos]

private lemma exists_determinant_increasing_perturbation
    (C : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] E)
    (hC : ‖C‖ ≤ 1) (p : EuclideanSpace 𝕜 (Fin 2))
    (hp : ‖C p‖ ≤ 1) (hp_large : √2 < ‖p‖) :
    ∃ D : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      ‖C.comp D‖ ≤ 1 ∧ 1 < ‖D.det‖ := by
  classical
  let R := ‖p‖
  have hR_pos : 0 < R := lt_trans (Real.sqrt_pos.2 (by norm_num)) hp_large
  let u : EuclideanSpace 𝕜 (Fin 2) := ((R⁻¹ : ℝ) : 𝕜) • p
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos hR_pos, R]
    exact inv_mul_cancel₀ hR_pos.ne'
  let v : Fin 2 → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ u
  have hv : Orthonormal 𝕜 (({0} : Set (Fin 2)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by
      apply Subtype.ext
      simpa using i.property.trans j.property.symm
    subst j
    simp only [Set.domRestrict_apply, v, ite_eq_left, inner_self_eq_norm_sq_to_K, hu, one_pow,
      RCLike.ofReal_one]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp)
  have hb_zero : b 0 = u := hb 0 (by simp)
  have hp_eq : p = ((R : ℝ) : 𝕜) • b 0 := by
    rw [hb_zero]
    simp only [u, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hR_pos.ne',
      RCLike.ofReal_one, one_smul]
  let ε := (R ^ 2 - 2) / (2 * (R ^ 2 - 1))
  have hR_sq : 2 < R ^ 2 := by
    have hsquare := (sq_lt_sq₀ (Real.sqrt_nonneg 2) hR_pos.le).2 hp_large
    rwa [Real.sq_sqrt (by norm_num)] at hsquare
  have hR_sq_sub_one : 0 < R ^ 2 - 1 := by linarith
  have hden : 0 < 2 * (R ^ 2 - 1) := mul_pos (by norm_num) hR_sq_sub_one
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact div_pos (by linarith) hden
  have hε_lt_one : ε < 1 := by
    dsimp only [ε]
    apply (div_lt_one hden).2
    nlinarith
  let a := √(1 + ε * (R ^ 2 - 1))
  let c := √(1 - ε)
  have ha_sq : a ^ 2 = 1 + ε * (R ^ 2 - 1) := by
    exact Real.sq_sqrt (by positivity)
  have hc_sq : c ^ 2 = 1 - ε := by
    exact Real.sq_sqrt (by linarith)
  have ha_pos : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (by linarith)
  let d : Fin 2 → 𝕜 := fun i ↦ if i = 0 then (a : 𝕜) else (c : 𝕜)
  let D₀ : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜)) (Matrix.diagonal d)
  let D : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (D₀.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  have hD : ‖C.comp D‖ ≤ 1 :=
    norm_comp_conjugate_diagonal_le_one C b R ε a c hC hR_pos hε_pos
      ha_pos hc_pos ha_sq hc_sq (by simpa only [hp_eq] using hp)
  refine ⟨D, hD, ?_⟩
  rw [show ‖D.det‖ = a * c from norm_det_conjugate_diagonal b a c ha_pos hc_pos]
  have hε_relation : 2 * ε * (R ^ 2 - 1) = R ^ 2 - 2 := by
    dsimp only [ε]
    field_simp
  have hprod_sq : 1 < (a * c) ^ 2 := by
    rw [mul_pow, ha_sq, hc_sq]
    nlinarith [mul_pos hε_pos (sub_pos.mpr hR_sq)]
  exact (sq_lt_sq₀ (by norm_num) (mul_pos ha_pos hc_pos).le).mp (by simpa using hprod_sq)

private lemma exists_maximal_determinant_map
    {H : Type*} [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] [FiniteDimensional 𝕜 H] [Nontrivial H]
    (e₀ : E ≃L[𝕜] H) :
    ∃ A : H →L[𝕜] E,
      ‖A‖ ≤ 1 ∧
      ((e₀ : E →L[𝕜] H).comp A).det ≠ 0 ∧
      ∀ B : H →L[𝕜] E, ‖B‖ ≤ 1 →
        ‖((e₀ : E →L[𝕜] H).comp B).det‖ ≤
          ‖((e₀ : E →L[𝕜] H).comp A).det‖ := by
  let : ProperSpace (H →L[𝕜] E) := FiniteDimensional.proper 𝕜 _
  let objective : (H →L[𝕜] E) → ℝ := fun A ↦ ‖((e₀ : E →L[𝕜] H).comp A).det‖
  have hcomp : Continuous (fun A : H →L[𝕜] E ↦ (e₀ : E →L[𝕜] H).comp A) := by
    rw [continuous_clm_apply]
    intro x
    fun_prop
  have hobjective : Continuous objective := by
    exact (ContinuousLinearMap.continuous_det.comp hcomp).norm
  obtain ⟨A, hA, hmax⟩ := (isCompact_closedBall (0 : H →L[𝕜] E) 1).exists_isMaxOn
    (by simp) hobjective.continuousOn
  have hA' : ‖A‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hA
  let r : ℝ := (‖(e₀.symm : H →L[𝕜] E)‖ + 1)⁻¹
  let B : H →L[𝕜] E := ((r : ℝ) : 𝕜) • (e₀.symm : H →L[𝕜] E)
  have hr_pos : 0 < r := by
    exact inv_pos.mpr (by positivity)
  have hr_ne : ((r : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast ne_of_gt hr_pos
  have hB : ‖B‖ ≤ 1 := by
    simp only [B, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
    simp only [r, inv_mul_eq_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hBdet : ((e₀ : E →L[𝕜] H).comp B).det ≠ 0 := by
    intro hzero
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero
    apply LinearMap.ker_eq_bot_of_injective
    intro x y hxy
    have hxy' : ((r : ℝ) : 𝕜) • x = ((r : ℝ) : 𝕜) • y := by
      simpa [B] using hxy
    have hzero : ((r : ℝ) : 𝕜) • (x - y) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact hxy'
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hr_ne)
  refine ⟨A, hA', ?_, fun C hC ↦ ?_⟩
  · intro hAdet
    have hle := hmax (by simpa only [Metric.mem_closedBall, dist_zero_right] using hB)
    change objective B ≤ objective A at hle
    simp only [objective, hAdet, norm_zero] at hle
    exact hBdet (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  · exact hmax (by simpa only [Metric.mem_closedBall, dist_zero_right] using hC)

private lemma norm_le_sqrt_two_mul_of_maximal_determinant
    [FiniteDimensional 𝕜 E]
    (e₀ : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin 2))
    (A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] E)
    (hA : ‖A‖ ≤ 1)
    (hdet : ((e₀ : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).comp A).det ≠ 0)
    (hmax : ∀ B : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] E, ‖B‖ ≤ 1 →
      ‖((e₀ : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).comp B).det‖ ≤
        ‖((e₀ : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).comp A).det‖) :
    ∀ x, ‖x‖ ≤ √2 * ‖A x‖ := by
  intro x
  by_contra hx
  rw [not_le] at hx
  have hAx : A x ≠ 0 := by
    intro hzero
    have hcompker :
        ((e₀ : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).comp A).toLinearMap.ker = ⊥ := by
      by_contra hk
      exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
    have hxzero : x = 0 := LinearMap.ker_eq_bot.mp hcompker (by simp [hzero])
    simp [hxzero] at hx
  let p : EuclideanSpace 𝕜 (Fin 2) := ((‖A x‖⁻¹ : ℝ) : 𝕜) • x
  have hp : ‖A p‖ ≤ 1 := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hAx
  have hp_large : √2 < ‖p‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
    rw [inv_mul_eq_div]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hAx)).mpr hx
  obtain ⟨D, hD, hDdet⟩ :=
    exists_determinant_increasing_perturbation A hA p hp hp_large
  have hmax' := hmax (A.comp D) hD
  have hfactor :
      ((e₀ : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).comp (A.comp D)).det =
        ((e₀ : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).comp A).det * D.det := by
    rw [← ContinuousLinearMap.comp_assoc]
    exact LinearMap.det_comp _ _
  rw [hfactor, norm_mul] at hmax'
  have hbase : 0 < ‖((e₀ : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).comp A).det‖ :=
    norm_pos_iff.mpr hdet
  nlinarith

private lemma exists_euclidean_equiv_with_norm_bounds
    [FiniteDimensional 𝕜 E]
    (hdim : finrank 𝕜 E = 2) :
    ∃ e : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      ‖(e : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2))‖ ≤ √2 ∧
        ‖(e.symm : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] E)‖ ≤ 1 := by
  let e₀ : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (hdim.trans finrank_euclideanSpace_fin.symm)
  obtain ⟨A, hA, hdet, hmax⟩ := exists_maximal_determinant_map e₀
  have hA_injective : Function.Injective A := by
    change Function.Injective A.toLinearMap
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot_of_injective
    intro x y hxy
    have hcompker :
        ((e₀ : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).comp A).toLinearMap.ker = ⊥ := by
      by_contra hk
      exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
    apply LinearMap.ker_eq_bot.mp hcompker
    exact congrArg e₀ hxy
  let Aequiv : EuclideanSpace 𝕜 (Fin 2) ≃L[𝕜] E :=
    (A.toLinearMap.linearEquivOfInjective hA_injective
      (finrank_euclideanSpace_fin.trans hdim.symm)).toContinuousLinearEquiv
  refine ⟨Aequiv.symm, ?_, hA⟩
  have hsymm : ‖(Aequiv.symm : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2))‖ ≤ √2 := by
    apply Aequiv.symm.toContinuousLinearMap.opNorm_le_bound (Real.sqrt_nonneg 2)
    intro x
    have h :=
      norm_le_sqrt_two_mul_of_maximal_determinant e₀ A hA hdet hmax (Aequiv.symm x)
    convert h using 1
    · rfl
    · congr 2
      change x = Aequiv (Aequiv.symm x)
      exact (Aequiv.apply_symm_apply x).symm
  exact hsymm

/-- Every two-dimensional real or complex normed space admits a Euclidean equivalence
with normalized distortion at most `√2`. -/
theorem exists_euclidean_equiv_with_pointwise_norm_bounds
    [FiniteDimensional 𝕜 E]
    (hdim : finrank 𝕜 E = 2) :
    ∃ e : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      ∀ x, (1 / √2) * ‖e x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖e x‖ := by
  obtain ⟨e, he, hesymm⟩ := exists_euclidean_equiv_with_norm_bounds hdim
  refine ⟨e, fun x ↦ ⟨?_, ?_⟩⟩
  · have hx : ‖e x‖ ≤ √2 * ‖x‖ :=
      ((e : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right he (norm_nonneg x))
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 (by simpa [mul_comm] using hx)
  · calc
      ‖x‖ = ‖e.symm (e x)‖ := congrArg norm (e.symm_apply_apply x).symm
      _ ≤ ‖(e.symm : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] E)‖ * ‖e x‖ :=
        (e.symm : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] E).le_opNorm (e x)
      _ ≤ 1 * ‖e x‖ := mul_le_mul_of_nonneg_right hesymm (norm_nonneg _)
      _ = ‖e x‖ := one_mul _

/-- The span of two linearly independent vectors admits a Euclidean equivalence
satisfying `‖x‖ ≤ ‖e x‖ ≤ √2 * ‖x‖`. -/
theorem exists_euclidean_equiv_span_pair_of_linearIndependent
    {f g : E} (hfg : LinearIndependent 𝕜 ![f, g]) :
    ∃ e : Submodule.span 𝕜 ({f, g} : Set E) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2),
      ∀ x : Submodule.span 𝕜 ({f, g} : Set E),
        ‖(x : E)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ Real.sqrt 2 * ‖(x : E)‖ := by
  have hdim : Module.finrank 𝕜 (Submodule.span 𝕜 ({f, g} : Set E)) = 2 := by
    rw [← Matrix.range_cons_cons_empty f g ![]]
    exact finrank_span_eq_card hfg
  let : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({f, g} : Set E)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨e, he⟩ := exists_euclidean_equiv_with_pointwise_norm_bounds hdim
  refine ⟨e.toLinearEquiv, fun x ↦ ⟨(he x).2, ?_⟩⟩
  change ‖e x‖ ≤ Real.sqrt 2 * ‖(x : E)‖
  exact (div_le_iff₀' (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp
    (by simpa only [one_div, inv_mul_eq_div, Submodule.norm_coe] using (he x).1)

/-- The normalized real form of the two-dimensional Euclidean renorming. -/
theorem exists_real_euclidean_equiv_norm_bounds
    [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E = 2) :
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ x, (1 / √2) * ‖e x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖e x‖ := by
  exact exists_euclidean_equiv_with_pointwise_norm_bounds hdim

/-- The normalized complex form of the two-dimensional Euclidean renorming. -/
theorem exists_complex_euclidean_equiv_norm_bounds
    [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (hdim : finrank ℂ E = 2) :
    ∃ e : E ≃L[ℂ] EuclideanSpace ℂ (Fin 2),
      ∀ x, (1 / √2) * ‖e x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖e x‖ := by
  exact exists_euclidean_equiv_with_pointwise_norm_bounds hdim

end PhaseRetrieval
