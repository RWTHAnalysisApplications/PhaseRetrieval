/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Geometry.Euclidean.Trilateration
import PhaseRetrieval.Retrieval.Frames.Discrete.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Phase retrieval with four vectors in `ℂ²`

Four vectors `φ₀, …, φ₃ ∈ ℂ²` do phase retrieval as soon as no `φₖ` with `k ≥ 1` is parallel to
`φ₀` and the three points `⟪φ₀, φₖ⟫ / det (φ₀, φₖ)` of the complex plane are not collinear. The
proof normalizes the family to `(1, 0), (β₁, 1), (β₂, 1), (β₃, 1)` by an invertible linear map and
rescaling; for this family, phase retrieval reduces to recovering a point of the plane from its
distances to `-conj βₖ`.
-/

open scoped InnerProductSpace ComplexConjugate

namespace PhaseRetrieval

private lemma inner_eq (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = conj (x 0) * y 0 + conj (x 1) * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_conj_mul_add {a b : ℂ} (ha : a ≠ 0) (c : ℂ) :
    ‖conj a * c + conj b‖ = ‖a‖ * dist (-conj (b / a)) c := by
  have ha' : conj a ≠ 0 := (map_ne_zero _).mpr ha
  rw [dist_comm, dist_eq_norm, ← Complex.norm_conj a, ← norm_mul, map_div₀]
  congr 1
  field_simp
  ring

private lemma phase_equivalent_of_fst_eq_zero {z w : EuclideanSpace ℂ (Fin 2)} (hz : z 0 = 0)
    (hw : w 0 = 0) (h : ‖z 1‖ = ‖w 1‖) : phase_equivalent (𝕜 := ℂ) z w := by
  rcases eq_or_ne (w 1) 0 with hw₁ | hw₁
  · refine ⟨1, norm_one, ?_⟩
    rw [hw₁, norm_zero, norm_eq_zero] at h
    ext i
    fin_cases i <;> simp [hz, hw, h, hw₁]
  · refine ⟨z 1 / w 1, by rw [norm_div, h, div_self (norm_ne_zero_iff.mpr hw₁)], ?_⟩
    ext i
    fin_cases i <;> simp [hz, hw, hw₁]

private lemma phase_equivalent_of_div_eq {z w : EuclideanSpace ℂ (Fin 2)} (hz : z 0 ≠ 0)
    (hw : w 0 ≠ 0) (h₀ : ‖z 0‖ = ‖w 0‖) (h : z 1 / z 0 = w 1 / w 0) :
    phase_equivalent (𝕜 := ℂ) z w := by
  refine ⟨z 0 / w 0, by rw [norm_div, h₀, div_self (norm_ne_zero_iff.mpr hw)], ?_⟩
  rw [div_eq_div_iff hz hw] at h
  ext i
  fin_cases i
  · simp [hw]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h

private lemma phase_equivalent_of_norm_eq {β : Fin 3 → ℂ} (hβ : ¬Collinear ℝ (Set.range β))
    {z w : EuclideanSpace ℂ (Fin 2)} (h₀ : ‖z 0‖ = ‖w 0‖)
    (hk : ∀ k, ‖conj (z 0) * β k + conj (z 1)‖ = ‖conj (w 0) * β k + conj (w 1)‖) :
    phase_equivalent (𝕜 := ℂ) z w := by
  rcases eq_or_ne (z 0) 0 with hz | hz
  · have hw : w 0 = 0 := by rwa [hz, norm_zero, eq_comm, norm_eq_zero] at h₀
    refine phase_equivalent_of_fst_eq_zero hz hw ?_
    simpa [hz, hw] using hk 0
  · have hw : w 0 ≠ 0 := by rwa [← norm_ne_zero_iff, ← h₀, norm_ne_zero_iff]
    refine phase_equivalent_of_div_eq hz hw h₀ ?_
    -- The points `-conj (z₁ / z₀)` and `-conj (w₁ / w₀)` have the same distances to all `βₖ`.
    refine (starRingEnd ℂ).injective (neg_inj.mp (eq_of_dist_eq_of_not_collinear
      Complex.finrank_real_complex hβ (z := -conj (z 1 / z 0)) (w := -conj (w 1 / w 0))
      fun k ↦ ?_))
    have hk' := hk k
    rw [norm_conj_mul_add hz, norm_conj_mul_add hw, h₀] at hk'
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hw) hk'

private lemma exists_not_phase_equivalent_of_collinear {β : Fin 3 → ℂ}
    (hcol : Collinear ℝ (Set.range β)) :
    ∃ z w : EuclideanSpace ℂ (Fin 2), ‖z 0‖ = ‖w 0‖ ∧
      (∀ k, ‖conj (z 0) * β k + conj (z 1)‖ = ‖conj (w 0) * β k + conj (w 1)‖) ∧
      ¬phase_equivalent (𝕜 := ℂ) z w := by
  have hβ := (forall_eq_of_dist_eq_iff_not_collinear Complex.finrank_real_complex).not.mpr
    (not_not.mpr hcol)
  push Not at hβ
  obtain ⟨p, q, hpq, hne⟩ := hβ
  refine ⟨!₂[1, -conj p], !₂[1, -conj q], by simp, fun k ↦ ?_, ?_⟩
  · simpa [← sub_eq_add_neg, ← dist_eq_norm, dist_comm] using hpq k
  · rintro ⟨α, -, hα⟩
    have h₀ := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hα
    have h₁ := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hα
    simp only [PiLp.smul_apply, smul_eq_mul] at h₀ h₁
    simp only [Fin.isValue, Matrix.cons_val_zero, mul_one] at h₀
    subst h₀
    exact hne ((starRingEnd ℂ).injective (by simpa using h₁))

/-- The vectors `(1, 0), (β₁, 1), (β₂, 1), (β₃, 1)` do phase retrieval in `ℂ²` if and only if the
points `β₁, β₂, β₃` of the complex plane are not collinear. -/
theorem does_phase_retrieval_cons_iff_not_collinear {β : Fin 3 → ℂ} :
    does_phase_retrieval (𝕜 := ℂ)
        (Fin.cons !₂[1, 0] fun k ↦ !₂[β k, 1] : Fin 4 → EuclideanSpace ℂ (Fin 2)) ↔
      ¬Collinear ℝ (Set.range β) := by
  rw [does_phase_retrieval_iff_pointwise]
  simp only [Fin.forall_fin_succ (n := 3), Fin.cons_zero, Fin.cons_succ, inner_eq]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, mul_zero, add_zero, Complex.norm_conj]
  constructor
  · intro h hcol
    obtain ⟨z, w, h₀, hk, hzw⟩ := exists_not_phase_equivalent_of_collinear hcol
    exact hzw (h z w ⟨h₀, hk⟩)
  · exact fun hβ z w ⟨h₀, hk⟩ ↦ phase_equivalent_of_norm_eq hβ h₀ hk

/-- The linear map `v ↦ (conj p * v₀ + conj q * v₁, -q * v₀ + p * v₁)`, sending `(p, q)` to
`(|p|² + |q|², 0)`. -/
private noncomputable def normalizingMap (p q : ℂ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := !₂[conj p * v 0 + conj q * v 1, -q * v 0 + p * v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma normalizingMap_injective {p q : ℂ} (hD : conj p * p + conj q * q ≠ 0) :
    Function.Injective (normalizingMap p q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have e₀ := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hv
  have e₁ := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hv
  simp only [normalizingMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.zero_apply] at e₀ e₁
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at e₀ e₁
  have h₀ : (conj p * p + conj q * q) * v 0 = 0 := by linear_combination p * e₀ - conj q * e₁
  have h₁ : (conj p * p + conj q * q) * v 1 = 0 := by linear_combination q * e₀ + conj p * e₁
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp h₀).resolve_left hD
  · exact (mul_eq_zero.mp h₁).resolve_left hD

private lemma conj_mul_add_conj_mul_ne_zero {p q : ℂ} (h : p ≠ 0 ∨ q ≠ 0) :
    conj p * p + conj q * q ≠ 0 := by
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_add,
    Complex.ofReal_ne_zero]
  rcases h with h | h
  · exact (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg q)).ne'
  · exact (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg p) (Complex.normSq_pos.mpr h)).ne'

/-- Four vectors `φ₀, …, φ₃ ∈ ℂ²` do phase retrieval if the determinants `det (φ₀, φₖ)`, `k ≥ 1`,
are nonzero and the points `⟪φ₀, φₖ⟫ / det (φ₀, φₖ)` are not collinear. -/
theorem does_phase_retrieval_of_not_collinear (φ : Fin 4 → EuclideanSpace ℂ (Fin 2))
    (hdet : ∀ k : Fin 3, φ 0 0 * φ k.succ 1 - φ 0 1 * φ k.succ 0 ≠ 0)
    (hcol : ¬Collinear ℝ (Set.range fun k : Fin 3 ↦
      ⟪φ 0, φ k.succ⟫_ℂ / (φ 0 0 * φ k.succ 1 - φ 0 1 * φ k.succ 0))) :
    does_phase_retrieval (𝕜 := ℂ) φ := by
  set μ : Fin 3 → ℂ := fun k ↦ φ 0 0 * φ k.succ 1 - φ 0 1 * φ k.succ 0
  have hφ : φ 0 0 ≠ 0 ∨ φ 0 1 ≠ 0 := by
    by_contra! h
    exact hdet 0 (by simp [h])
  have hD := conj_mul_add_conj_mul_ne_zero hφ
  have hc : ∀ n, (Fin.cons (conj (φ 0 0) * φ 0 0 + conj (φ 0 1) * φ 0 1)⁻¹
      fun k ↦ (μ k)⁻¹ : Fin 4 → ℂ) n ≠ 0 :=
    Fin.cases (inv_ne_zero hD) fun k ↦ inv_ne_zero (hdet k)
  let e := (LinearEquiv.ofInjectiveEndo _ (normalizingMap_injective hD)).toContinuousLinearEquiv
  -- Normalizing by `e` and rescaling turns `φ` into `(1, 0), (β₁, 1), (β₂, 1), (β₃, 1)`.
  rw [← does_phase_retrieval_comp_iff e, ← does_phase_retrieval_smul_iff hc]
  convert (does_phase_retrieval_cons_iff_not_collinear
    (β := fun k ↦ ⟪φ 0, φ k.succ⟫_ℂ / μ k)).mpr hcol using 1
  funext n
  refine Fin.cases ?_ (fun k ↦ ?_) n <;> ext i <;> fin_cases i
  · simpa [e, normalizingMap] using inv_mul_cancel₀ hD
  · have h : -(φ 0 1 * φ 0 0) + φ 0 0 * φ 0 1 = 0 := by ring
    simp [e, normalizingMap, h]
  · simp [e, normalizingMap, inner_eq, div_eq_inv_mul]
  · have hμ : -(φ 0 1 * φ k.succ 0) + φ 0 0 * φ k.succ 1 = μ k := by ring
    have hk : (μ k)⁻¹ * μ k = 1 := inv_mul_cancel₀ (hdet k)
    simp [e, normalizingMap, hμ, hk]

end PhaseRetrieval
