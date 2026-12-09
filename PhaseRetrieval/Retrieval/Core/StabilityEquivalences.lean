/-
Copyright (c) 2026 Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.OrthogonalReduction

/-!
# Equivalence of Hölder and Lipschitz stability

This file proves that Hölder stable phase retrieval (SPR) implies Lipschitz-SPR
on subspaces `F` for measurements `M` satisfying:
* `∀ ω : 𝕜, ‖ω‖ = 1 → ∀ f ∈ F, M (ωf) = M f`.
* `∀ f, g ∈ F, ∀ 0 ≤ r ≤ 1 / 2, ‖M(f-r(f + g))-M(g-r(f + g))‖ ≤ ‖M f - M g‖`.
-/

namespace PhaseRetrieval

variable {𝕜 E R : Type*} [RCLike 𝕜]
variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiSeminorm E]
variable [AddCommGroup R] [Norm R] [IsQuasiSeminorm R]
variable {M : E → R} {s : Set E}

variable {C A D : ℝ} (hC : 0 < C) (hA : 0 < A) (hD : 0 < D)
variable {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1)

section SeparatedPairs

include hC hγ_pos hγ_le in
private lemma le_mul_of_holder_bound {d m B t : ℝ}
    (hd : 0 ≤ d) (hm : 0 ≤ m) (hB : 0 < B) (ht : 0 ≤ t)
    (hsize : t ≤ B * d) (h : d ≤ C * m ^ γ * t ^ (1 - γ)) :
    d ≤ C ^ (1 / γ) * B ^ ((1 - γ) / γ) * m := by
  rcases hd.eq_or_lt with rfl | hd
  · positivity
  · have hbound := h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht hsize (sub_nonneg.mpr hγ_le))
      (mul_nonneg hC.le (Real.rpow_nonneg hm γ)))
    have hpow : d ^ γ ≤ C * m ^ γ * B ^ (1 - γ) :=
      le_of_mul_le_mul_right (a := d ^ (1 - γ)) (by
        simpa only [← Real.rpow_add hd, add_sub_cancel, Real.rpow_one,
          Real.mul_rpow hB.le hd.le, mul_assoc] using hbound)
        (Real.rpow_pos_of_pos hd (1 - γ))
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hd.le γ) hpow
      (inv_nonneg.mpr hγ_pos.le)
    rw [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg hm γ))
      (Real.rpow_nonneg hB.le (1 - γ)), Real.mul_rpow hC.le (Real.rpow_nonneg hm γ)] at hroot
    simpa only [← Real.rpow_mul hd.le, ← Real.rpow_mul hm, ← Real.rpow_mul hB.le,
      mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one, div_eq_mul_inv, one_mul, mul_one,
      mul_assoc, mul_comm, mul_left_comm] using hroot

include hC hD hγ_pos hγ_le in
/-- A Hölder-SPR estimate over *almost-orthogonal pairs* can be transferred
into a Lipschitz-SPR estimate, with a change of stability constant. -/
private lemma phaseDistance_le_of_holder_of_separated
    {u v : E}
    (hholder : inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ≤ C * ‖M u - M v‖ ^ γ * (‖u‖ + ‖v‖) ^ (1 - γ))
    (hsep : (1 / D) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖) :
    inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ≤ C ^ (1 / γ) * (Real.sqrt 2 * D) ^ ((1 - γ) / γ) * ‖M u - M v‖
    := by
  rw [one_div, inv_mul_le_iff₀ hD] at hsep
  refine le_mul_of_holder_bound hC hγ_pos hγ_le (phaseDistance_nonneg u v)
    (IsQuasiSeminorm.norm_nonneg _) (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hD)
    (add_nonneg (IsQuasiSeminorm.norm_nonneg _) (IsQuasiSeminorm.norm_nonneg _))
    ?_ hholder
  calc
    ‖u‖ + ‖v‖ ≤ Real.sqrt (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) :=
      Real.le_sqrt_of_sq_le add_sq_le
    _ = Real.sqrt 2 * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) := Real.sqrt_mul (by norm_num) _
    _ ≤ Real.sqrt 2 * D * inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsep (Real.sqrt_nonneg 2)

include hA hD in
/-- Hölder-SPR implies Lipschitz-SPR when every pair admit a separated replacement
with controlled phase distance and no greater measurement discrepancy. -/
theorem has_lipschitz_SPR_of_has_holder_SPR_of_separated_pairs
    (hholder : has_holder_SPR_on (𝕜 := 𝕜) M C γ s)
    (hpair : ∀ f ∈ s, ∀ g ∈ s, ∃ u ∈ s, ∃ v ∈ s,
      inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ A * inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ∧
        (1 / D) * Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ ∧
          ‖M u - M v‖ ≤ ‖M f - M g‖) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) M
      (A * C ^ (1 / γ) * (Real.sqrt 2 * D) ^ ((1 - γ) / γ)) s := by
  have hC := hholder.1
  refine ⟨by positivity, fun f hf g hg ↦ ?_⟩
  obtain ⟨u, hu, v, hv, hd, hsep, hM⟩ := hpair f hf g hg
  calc
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ A * inf_{‖ω : 𝕜‖ = 1} ‖u - ω • v‖ := hd
    _ ≤ A * (C ^ (1 / γ) * (Real.sqrt 2 * D) ^ ((1 - γ) / γ) * ‖M u - M v‖) :=
      mul_le_mul_of_nonneg_left
        (phaseDistance_le_of_holder_of_separated hC hD hholder.2.1 hholder.2.2.1
          (hholder.2.2.2 u hu v hv) hsep) hA.le
    _ = A * C ^ (1 / γ) * (Real.sqrt 2 * D) ^ ((1 - γ) / γ) * ‖M u - M v‖ :=
      by ring
    _ ≤ A * C ^ (1 / γ) * (Real.sqrt 2 * D) ^ ((1 - γ) / γ) * ‖M f - M g‖ :=
      mul_le_mul_of_nonneg_left hM (by positivity)

end SeparatedPairs

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For phase-invariant measurements whose discrepancy decreases under simultaneous mixing,
Hölder-SPR on a real or complex inner product subspace implies Lipschitz-SPR with constant
`C ^ (1 / γ) * (Real.sqrt 2) ^ ((1 - γ) / γ)`. -/
theorem has_lipschitz_SPR_on_of_has_holder_SPR_on_innerProduct
    (F : Submodule 𝕜 H) (M : H → R)
    (hM_phase : ∀ (ω : 𝕜), ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - (r : 𝕜) • (f + g)) - M (g - (r : 𝕜) • (f + g))‖ ≤ ‖M f - M g‖)
    (hholder : has_holder_SPR_on (𝕜 := 𝕜) M C γ (F : Set H)) :
    has_lipschitz_SPR_on (𝕜 := 𝕜) M
      (C ^ (1 / γ) * (Real.sqrt 2) ^ ((1 - γ) / γ)) (F : Set H) := by
  suffices h : has_lipschitz_SPR_on (𝕜 := 𝕜) M
      (1 * C ^ (1 / γ) * (Real.sqrt 2 * 1) ^ ((1 - γ) / γ)) (F : Set H) by
    simpa only [one_mul, mul_one] using h
  apply has_lipschitz_SPR_of_has_holder_SPR_of_separated_pairs zero_lt_one zero_lt_one hholder
  intro f hf g hg
  obtain ⟨u, hu, v, hv, huv, hd, hM⟩ :=
    exists_orthogonal_pair F M hM_phase hM_mix hf hg
  have hspan : Submodule.span 𝕜 ({f, g} : Set H) ≤ F :=
    Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hf, hg⟩)
  refine ⟨u, hspan hu, v, hspan hv, ?_, ?_, hM⟩
  · simpa only [one_mul] using hd.symm.le
  · simpa only [div_one, one_mul] using
      (phaseDistance_eq_sqrt_of_inner_eq_zero huv).symm.le

end InnerProduct

section QuasiNormedReal

variable {E : Type*} [AddCommGroup E] [Norm E] [IsQuasiNorm E] [QuasiNormedSpace ℝ E]
variable {K : ℝ}

/-- For phase-invariant measurements whose discrepancy decreases under simultaneous mixing,
Hölder-SPR on a real quasi-normed subspace with quasi-triangle constant `K` implies
Lipschitz-SPR with constant `C ^ (1 / γ) * (2 * K) ^ ((1 - γ) / γ)`. -/
theorem has_lipschitz_SPR_on_of_has_holder_SPR_on_quasiNormed_real
    (F : Submodule ℝ E) (M : E → R) (hK : IsQuasiTriangleConstant E K)
    (hM_phase : ∀ ω : ℝ, ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - r • (f + g)) - M (g - r • (f + g))‖ ≤ ‖M f - M g‖)
    (hholder : has_holder_SPR_on (𝕜 := ℝ) M C γ (F : Set E)) :
    has_lipschitz_SPR_on (𝕜 := ℝ) M
      (C ^ (1 / γ) * (2 * K) ^ ((1 - γ) / γ)) (F : Set E) := by
  apply has_lipschitz_SPR_on_of_almost_orthogonal_real F M (hK := hK)
    hM_phase hM_mix le_rfl
    (mul_pos (Real.rpow_pos_of_pos hholder.1 _)
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) hK.pos) _))
  intro u hu v hv hsep
  simpa only [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
    phaseDistance_le_of_holder_of_separated hholder.1
      (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hK.pos)
      hholder.2.1 hholder.2.2.1 (hholder.2.2.2 u hu v hv) hsep

/-- For phase-invariant measurements whose discrepancy decreases under simultaneous mixing,
Hölder-SPR at any fixed exponent `0 < γ ≤ 1` is equivalent to Lipschitz-SPR
on a real quasi-normed subspace, allowing different recovery constants. -/
theorem exists_has_holder_SPR_on_iff_exists_has_lipschitz_SPR_on_quasiNormed_real
    (F : Submodule ℝ E) (M : E → R)
    (hM_phase : ∀ ω : ℝ, ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - r • (f + g)) - M (g - r • (f + g))‖ ≤ ‖M f - M g‖)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (∃ C : ℝ, has_holder_SPR_on (𝕜 := ℝ) M C γ (F : Set E)) ↔
      ∃ L : ℝ, has_lipschitz_SPR_on (𝕜 := ℝ) M L (F : Set E) := by
  obtain ⟨K, hK⟩ := IsQuasiSeminorm.exists_quasi_triangle_constant (E := E)
  constructor
  · exact fun ⟨C, hC⟩ ↦ ⟨_,
      has_lipschitz_SPR_on_of_has_holder_SPR_on_quasiNormed_real F M hK hM_phase hM_mix hC⟩
  · exact fun ⟨L, hL⟩ ↦ ⟨_,
      has_holder_SPR_on_of_has_lipschitz_SPR_on_quasiSeminorm hK hγ hγ₁ hL⟩

end QuasiNormedReal

section QuasiNormedComplex

variable {E : Type*} [AddCommGroup E] [Norm E] [IsQuasiNorm E] [QuasiNormedSpace ℂ E]
variable (F : Submodule ℂ E) (M : E → R)
variable (hM_phase : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - (r : ℂ) • (f + g)) - M (g - (r : ℂ) • (f + g))‖ ≤ ‖M f - M g‖)

include hM_phase hM_mix in
/-- For phase-invariant measurements whose discrepancy decreases under simultaneous mixing,
uniform Euclidean comparison with distortion `D` converts Hölder-SPR on a complex quasi-normed
subspace into Lipschitz-SPR with constant `D * C ^ (1 / γ) * (Real.sqrt 2 * D) ^ ((1 - γ) / γ)`. -/
theorem has_lipschitz_SPR_on_of_has_holder_SPR_on_quasiNormed_complex
    (hD : 1 ≤ D)
    (hCompare : ∀ f ∈ F, ∀ g ∈ F, LinearIndependent ℂ ![f, g] →
      ∃ e : Submodule.span ℂ ({f, g} : Set E) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ x : Submodule.span ℂ ({f, g} : Set E),
          ‖(x : E)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖(x : E)‖)
    (hholder : has_holder_SPR_on (𝕜 := ℂ) M C γ (F : Set E)) :
    has_lipschitz_SPR_on (𝕜 := ℂ) M
      (D * C ^ (1 / γ) * (Real.sqrt 2 * D) ^ ((1 - γ) / γ)) (F : Set E) := by
  apply has_lipschitz_SPR_of_has_holder_SPR_of_separated_pairs
    (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hD) hholder
  intro f hf g hg
  have hspan : Submodule.span ℂ ({f, g} : Set E) ≤ F :=
    Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hf, hg⟩)
  by_cases hfg : LinearIndependent ℂ ![f, g]
  · obtain ⟨e, he⟩ := hCompare f hf g hg hfg
    obtain ⟨u, v, _, hd, hsep, hM⟩ :=
      exists_orthogonal_pair_of_linearEquiv F M hM_phase hM_mix hf hg e D hD he
    exact ⟨(u : E), hspan u.property, (v : E), hspan v.property, hd, hsep, hM⟩
  · obtain ⟨u, hu, v, hv, hd, hsep, hM⟩ :=
      exists_separated_pair_of_not_linearIndependent F M hM_phase hM_mix hD hf hg hfg
    exact ⟨u, hspan hu, v, hspan hv, hd, hsep, hM⟩

include hM_phase hM_mix in
/-- Under phase invariance, decreasing discrepancy under simultaneous mixing, and uniform
Euclidean comparison, Hölder-SPR at any fixed exponent `0 < γ ≤ 1` is equivalent
to Lipschitz-SPR on a complex quasi-normed subspace, allowing different recovery constants. -/
theorem exists_has_holder_SPR_on_iff_exists_has_lipschitz_SPR_on_quasiNormed_complex
    (hD : 1 ≤ D)
    (hCompare : ∀ f ∈ F, ∀ g ∈ F, LinearIndependent ℂ ![f, g] →
      ∃ e : Submodule.span ℂ ({f, g} : Set E) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2),
        ∀ x : Submodule.span ℂ ({f, g} : Set E),
          ‖(x : E)‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ D * ‖(x : E)‖)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (∃ C : ℝ, has_holder_SPR_on (𝕜 := ℂ) M C γ (F : Set E)) ↔
      ∃ L : ℝ, has_lipschitz_SPR_on (𝕜 := ℂ) M L (F : Set E) := by
  obtain ⟨K, hK⟩ := IsQuasiSeminorm.exists_quasi_triangle_constant (E := E)
  constructor
  · exact fun ⟨C, hC⟩ ↦ ⟨_,
      has_lipschitz_SPR_on_of_has_holder_SPR_on_quasiNormed_complex F M hM_phase hM_mix
        hD hCompare hC⟩
  · exact fun ⟨L, hL⟩ ↦ ⟨_,
      has_holder_SPR_on_of_has_lipschitz_SPR_on_quasiSeminorm hK hγ hγ₁ hL⟩

end QuasiNormedComplex

section NormedReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For phase-invariant measurements whose discrepancy decreases under simultaneous mixing,
Hölder-SPR on a real normed subspace implies Lipschitz-SPR with constant
`C ^ (1 / γ) * 2 ^ ((1 - γ) / γ)`. -/
theorem has_lipschitz_SPR_on_of_has_holder_SPR_on_normed_real
    (F : Submodule ℝ E) (M : E → R)
    (hM_phase : ∀ ω : ℝ, ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - r • (f + g)) - M (g - r • (f + g))‖ ≤ ‖M f - M g‖)
    (hholder : has_holder_SPR_on (𝕜 := ℝ) M C γ (F : Set E)) :
    has_lipschitz_SPR_on (𝕜 := ℝ) M
      (C ^ (1 / γ) * 2 ^ ((1 - γ) / γ)) (F : Set E) := by
  simpa only [mul_one] using
    has_lipschitz_SPR_on_of_has_holder_SPR_on_quasiNormed_real F M
      (K := 1) ⟨le_rfl, fun f g ↦ by simpa only [one_mul] using norm_add_le f g⟩
      hM_phase hM_mix hholder

end NormedReal

section NormedComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For phase-invariant measurements whose discrepancy decreases under simultaneous mixing,
Hölder-SPR on a complex normed subspace implies Lipschitz-SPR with constant
`√2 * C ^ (1 / γ) * 2 ^ ((1 - γ) / γ)`. -/
theorem has_lipschitz_SPR_on_of_has_holder_SPR_on_normed_complex
    (F : Submodule ℂ E) (M : E → R)
    (hM_phase : ∀ ω : ℂ, ‖ω‖ = 1 → ∀ f ∈ F, M (ω • f) = M f)
    (hM_mix : ∀ f ∈ F, ∀ g ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      ‖M (f - (r : ℂ) • (f + g)) - M (g - (r : ℂ) • (f + g))‖ ≤ ‖M f - M g‖)
    (hholder : has_holder_SPR_on (𝕜 := ℂ) M C γ (F : Set E)) :
    has_lipschitz_SPR_on (𝕜 := ℂ) M
      (Real.sqrt 2 * C ^ (1 / γ) * 2 ^ ((1 - γ) / γ)) (F : Set E) := by
  suffices h : has_lipschitz_SPR_on (𝕜 := ℂ) M
      (Real.sqrt 2 * C ^ (1 / γ) * (Real.sqrt 2 * Real.sqrt 2) ^ ((1 - γ) / γ))
      (F : Set E) by
    simpa only [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using h
  refine has_lipschitz_SPR_on_of_has_holder_SPR_on_quasiNormed_complex F M hM_phase hM_mix
    (by norm_num) ?_ hholder
  intro f _ g _ hfg
  have hdim : Module.finrank ℂ (Submodule.span ℂ ({f, g} : Set E)) = 2 := by
    rw [← Matrix.range_cons_cons_empty f g ![]]
    exact finrank_span_eq_card hfg
  let : FiniteDimensional ℂ (Submodule.span ℂ ({f, g} : Set E)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨e, he⟩ := exists_euclidean_equiv_with_pointwise_norm_bounds hdim
  refine ⟨e.toLinearEquiv, fun x ↦ ⟨(he x).2, ?_⟩⟩
  change ‖e x‖ ≤ Real.sqrt 2 * ‖(x : E)‖
  exact (div_le_iff₀' (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp
    (by simpa only [one_div, inv_mul_eq_div, Submodule.norm_coe] using (he x).1)

end NormedComplex

end PhaseRetrieval
