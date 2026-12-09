/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import PhaseRetrieval.Retrieval.InnerProductMeasurements.Stability.Basic

/-!
# Stability of phase retrieval in infinite dimensions

In an infinite-dimensional Hilbert space, no family of vectors has Lipschitz-stable or
Hölder-stable magnitude measurements. Hölder stability still holds on vectors that are
approximated sufficiently fast by finite-dimensional subspaces.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval.InnerProductMeasurements

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]

private lemma exists_unit_mem_orthogonal_span_of_finite
    (hH : ¬ FiniteDimensional 𝕜 H) {s : Set H} (hs : s.Finite) :
    ∃ ψ : H, ‖ψ‖ = 1 ∧ ψ ∈ (Submodule.span 𝕜 s)ᗮ := by
  let W : Submodule 𝕜 H := Submodule.span 𝕜 s
  let : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 hs
  have hW : W ≠ ⊤ := by
    intro hWtop
    apply hH
    exact FiniteDimensional.of_surjective W.subtype fun x ↦
      ⟨⟨x, by rw [hWtop]; simp⟩, rfl⟩
  have hWorth : Wᗮ ≠ ⊥ := fun h ↦ hW (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨x, hxW, hx⟩ := (Submodule.ne_bot_iff Wᗮ).mp hWorth
  exact ⟨(‖x‖⁻¹ : 𝕜) • x, norm_smul_inv_norm hx, Wᗮ.smul_mem _ hxW⟩

private lemma sq_norm_add_sub_norm_sub_le (z w : 𝕜) :
    (‖z + w‖ - ‖z - w‖) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
  have h := abs_norm_sub_norm_le (z + w) (-(z - w))
  rw [norm_neg] at h
  have heq : z + w - -(z - w) = 2 * z := by ring
  rw [heq, norm_mul] at h
  have h' : |‖z + w‖ - ‖z - w‖| ≤ 2 * ‖z‖ := by simpa using h
  calc
    (‖z + w‖ - ‖z - w‖) ^ 2 = |‖z + w‖ - ‖z - w‖| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * ‖z‖) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h'
    _ = 4 * ‖z‖ ^ 2 := by ring

private lemma norm_one_sub_sq_add_norm_one_add_sq (α : 𝕜) (hα : ‖α‖ = 1) :
    ‖1 - α‖ ^ 2 + ‖1 + α‖ ^ 2 = 4 := by
  have hαsq : ‖α‖ ^ 2 = 1 := by rw [hα]; norm_num
  rw [RCLike.norm_sq_eq_def] at hαsq
  rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def]
  simp
  nlinarith

private lemma one_le_phaseDistance_add_sub_of_inner_eq_zero {u ψ : H}
    (hu : ‖u‖ = 1) (hψ : ‖ψ‖ = 1) (h : ⟪u, ψ⟫_𝕜 = 0) :
    1 ≤ min_{‖ω : 𝕜‖ = 1} ‖(u + ψ) - ω • (u - ψ)‖ := by
  apply le_csInf
  · exact ⟨‖(u + ψ) - (u - ψ)‖, 1, by simp⟩
  · rintro d ⟨α, hα, rfl⟩
    have hdecomp : (u + ψ) - α • (u - ψ) = (1 - α) • u + (1 + α) • ψ := by module
    have horth : ⟪(1 - α) • u, (1 + α) • ψ⟫_𝕜 = 0 := by
      simp [inner_smul_left, inner_smul_right, h]
    have hnorm_sq : ‖(u + ψ) - α • (u - ψ)‖ ^ 2 = 4 := by
      rw [hdecomp]
      calc
        ‖(1 - α) • u + (1 + α) • ψ‖ ^ 2 = ‖(1 - α) • u‖ ^ 2 + ‖(1 + α) • ψ‖ ^ 2 := by
          simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
        _ = ‖1 - α‖ ^ 2 + ‖1 + α‖ ^ 2 := by
          rw [show ‖(1 - α) • u‖ = ‖1 - α‖ * ‖u‖ from norm_smul _ _,
            show ‖(1 + α) • ψ‖ = ‖1 + α‖ * ‖ψ‖ from norm_smul _ _, hu, hψ, mul_one, mul_one]
        _ = 4 := norm_one_sub_sq_add_norm_one_add_sq α hα
    nlinarith [norm_nonneg ((u + ψ) - α • (u - ψ))]

private lemma norm_add_add_norm_sub_le_four {u ψ : H} (hu : ‖u‖ = 1) (hψ : ‖ψ‖ = 1) :
    ‖u + ψ‖ + ‖u - ψ‖ ≤ 4 :=
  calc ‖u + ψ‖ + ‖u - ψ‖ ≤ (‖u‖ + ‖ψ‖) + (‖u‖ + ‖ψ‖) :=
        add_le_add (norm_add_le _ _) (norm_sub_le _ _)
    _ = 4 := by rw [hu, hψ]; norm_num

/-- In an infinite-dimensional Hilbert space, every family with square summable coefficients
admits vectors `f` and `g` with `‖f‖ + ‖g‖ ≤ 4` at phase distance at least `1` whose magnitude
measurements are arbitrarily close. -/
theorem exists_phase_separated_vectors_with_close_measurements {I : Type*}
    (hH : ¬ FiniteDimensional 𝕜 H) {Φ : I → H}
    (hΦ : has_square_summable_coefficients (𝕜 := 𝕜) Φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f g : H, ‖f‖ + ‖g‖ ≤ 4 ∧ 1 ≤ min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ∧
      ‖𝓐 hΦ f - 𝓐 hΦ g‖ < δ := by
  -- A unit vector `u` has small coefficients outside a finite index set `s`; a unit vector `ψ`
  -- orthogonal to `u` and to `Φ n` for `n ∈ s` then gives the pair `u + ψ`, `u - ψ`.
  obtain ⟨u, hu, -⟩ := exists_unit_mem_orthogonal_span_of_finite hH Set.finite_empty
  let a : I → ℝ := fun n ↦ ‖⟪u, Φ n⟫_𝕜‖ ^ 2
  obtain ⟨s, hs⟩ := ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero a)).2 (δ ^ 2 / 4)
    (by positivity)).exists
  obtain ⟨ψ, hψ, hψ_orth⟩ := exists_unit_mem_orthogonal_span_of_finite hH
    ((s.finite_toSet.image Φ).insert u)
  have huψ : ⟪u, ψ⟫_𝕜 = 0 := hψ_orth u (Submodule.subset_span (Set.mem_insert _ _))
  have hψΦ (n : I) (hn : n ∈ s) : ⟪ψ, Φ n⟫_𝕜 = 0 := inner_eq_zero_symm.1 <|
    hψ_orth _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩))
  refine ⟨u + ψ, u - ψ, norm_add_add_norm_sub_le_four hu hψ,
    one_le_phaseDistance_add_sub_of_inner_eq_zero hu hψ huψ, ?_⟩
  let q : I → ℝ := fun n ↦ (‖⟪u + ψ, Φ n⟫_𝕜‖ - ‖⟪u - ψ, Φ n⟫_𝕜‖) ^ 2
  have hq : HasSum q (‖𝓐 hΦ (u + ψ) - 𝓐 hΦ (u - ψ)‖ ^ 2) :=
    hasSum_norm_inner_sub_norm_inner_sq hΦ _ _
  have hsupp : Function.support q ⊆ ((s : Set I)ᶜ : Set I) := fun n hn hns ↦ hn <| by
    simp [q, inner_add_left, inner_sub_left, hψΦ n hns]
  have hterm (n : ((s : Set I)ᶜ : Set I)) : q n ≤ 4 * a n := by
    simpa only [q, a, inner_add_left, inner_sub_left] using sq_norm_add_sub_norm_sub_le _ _
  have hle : ‖𝓐 hΦ (u + ψ) - 𝓐 hΦ (u - ψ)‖ ^ 2 ≤ 4 * ∑' n : {n // n ∉ s}, a n :=
    hasSum_le hterm ((hasSum_subtype_iff_of_support_subset hsupp).2 hq)
      (((hΦ u).subtype _).hasSum.mul_left 4)
  nlinarith [norm_nonneg (𝓐 hΦ (u + ψ) - 𝓐 hΦ (u - ψ))]

private lemma exists_pos_forall_mul_rpow_mul_rpow_lt_one {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (hγ₁ : γ ≤ 1) :
    ∃ δ > 0, ∀ x s : ℝ, 0 ≤ x → x < δ → 0 ≤ s → s ≤ 4 → C * x ^ γ * s ^ (1 - γ) < 1 := by
  have hK : 0 < C * (4 : ℝ) ^ (1 - γ) := by positivity
  refine ⟨(C * (4 : ℝ) ^ (1 - γ))⁻¹ ^ (1 / γ), by positivity, fun x s hx hxδ hs hs₄ ↦ ?_⟩
  have hxγ : x ^ γ < (C * (4 : ℝ) ^ (1 - γ))⁻¹ := by
    have h := Real.rpow_lt_rpow hx hxδ hγ
    rwa [← Real.rpow_mul (inv_nonneg.mpr hK.le), one_div, inv_mul_cancel₀ hγ.ne',
      Real.rpow_one] at h
  calc C * x ^ γ * s ^ (1 - γ) ≤ C * x ^ γ * 4 ^ (1 - γ) := by gcongr
    _ = C * 4 ^ (1 - γ) * x ^ γ := by ring
    _ < C * 4 ^ (1 - γ) * (C * 4 ^ (1 - γ))⁻¹ := mul_lt_mul_of_pos_left hxγ hK
    _ = 1 := mul_inv_cancel₀ hK.ne'

/-- In an infinite-dimensional Hilbert space, no family of vectors has Hölder-stable magnitude
measurements. -/
theorem not_does_holder_SPR_of_not_finiteDimensional {I : Type*}
    (hH : ¬ FiniteDimensional 𝕜 H) (Φ : I → H) :
    ¬ does_holder_SPR (𝕜 := 𝕜) Φ := by
  rintro ⟨C, γ, hΦ, hC, hγ, hγ₁, hstable⟩
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_forall_mul_rpow_mul_rpow_lt_one hC hγ hγ₁
  obtain ⟨f, g, hnorm, hphase, hmeasure⟩ :=
    exists_phase_separated_vectors_with_close_measurements hH hΦ hδ
  exact (not_lt_of_ge hphase) <| (hstable f g).trans_lt <|
    hlt _ _ (norm_nonneg _) hmeasure (by positivity) hnorm

/-- In an infinite-dimensional Hilbert space, no family of vectors has Lipschitz-stable
magnitude measurements. -/
theorem not_does_lipschitz_SPR_of_not_finiteDimensional {I : Type*}
    (hH : ¬ FiniteDimensional 𝕜 H) (Φ : I → H) :
    ¬ does_lipschitz_SPR (𝕜 := 𝕜) Φ :=
  fun ⟨C, h⟩ ↦ not_does_holder_SPR_of_not_finiteDimensional hH Φ
    ⟨C ^ (1 : ℝ), 1, does_holder_SPR_with_of_does_lipschitz_SPR_with one_pos le_rfl h⟩

private lemma tendsto_growth_times_negative_rpow
    (G : ℕ → ℝ) (hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    {a γ : ℝ} (ha : 0 < a) (hγ : 1 < γ) :
    Filter.Tendsto (fun m ↦ (1 + G m * a) * G (m + 1) ^ (-γ))
      Filter.atTop (nhds 0) := by
  have hG_shift : Filter.Tendsto (fun m ↦ G (m + 1)) Filter.atTop Filter.atTop :=
    hG_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have hpow_gamma :
      Filter.Tendsto (fun m ↦ G (m + 1) ^ (-γ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (zero_lt_one.trans hγ)).comp hG_shift
  have hpow_sub :
      Filter.Tendsto (fun m ↦ G (m + 1) ^ (-(γ - 1))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp hG_shift
  have hbound : Filter.Tendsto
      (fun m ↦ G (m + 1) ^ (-γ) + a * G (m + 1) ^ (-(γ - 1)))
      Filter.atTop (nhds 0) := by
    simpa using hpow_gamma.add (hpow_sub.const_mul a)
  have hG_pos : ∀ᶠ m : ℕ in Filter.atTop, 0 < G m :=
    hG_tendsto (Filter.eventually_gt_atTop 0)
  apply squeeze_zero' (f := fun m ↦ (1 + G m * a) * G (m + 1) ^ (-γ))
    (g := fun m ↦ G (m + 1) ^ (-γ) + a * G (m + 1) ^ (-(γ - 1)))
  · filter_upwards [hG_pos] with m hm
    have hm' : 0 < G (m + 1) := hm.trans_le (hG_mono (Nat.le_succ m))
    positivity
  · filter_upwards [hG_pos] with m hm
    have hmono : G m ≤ G (m + 1) := hG_mono (Nat.le_succ m)
    have hm' : 0 < G (m + 1) := hm.trans_le hmono
    have hrpow : G (m + 1) * G (m + 1) ^ (-γ) =
        G (m + 1) ^ (-(γ - 1)) := by
      calc
        G (m + 1) * G (m + 1) ^ (-γ) =
            G (m + 1) ^ (1 : ℝ) * G (m + 1) ^ (-γ) := by rw [Real.rpow_one]
        _ = G (m + 1) ^ ((1 : ℝ) + -γ) := (Real.rpow_add hm' _ _).symm
        _ = G (m + 1) ^ (-(γ - 1)) := by ring_nf
    calc
      (1 + G m * a) * G (m + 1) ^ (-γ) =
          G (m + 1) ^ (-γ) + a * (G m * G (m + 1) ^ (-γ)) := by ring
      _ ≤ G (m + 1) ^ (-γ) + a * (G (m + 1) * G (m + 1) ^ (-γ)) := by
        gcongr
      _ = G (m + 1) ^ (-γ) + a * G (m + 1) ^ (-(γ - 1)) := by rw [hrpow]
  · exact hbound

private lemma discrete_estimates_force_zero
    (G : ℕ → ℝ) (hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    {a R γ S D : ℝ} (ha : 0 < a) (_hR : 0 < R) (hγ : 1 < γ)
    (_hS : 0 ≤ S) (hD : 0 ≤ D)
    (hest : ∀ m,
      D ≤ (1 + G m * a) * (G (m + 1) ^ (-γ) * R * S)) :
    D = 0 := by
  have hlim : Filter.Tendsto
      (fun m ↦ ((1 + G m * a) * G (m + 1) ^ (-γ)) * (R * S))
      Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_growth_times_negative_rpow G hG_mono hG_tendsto ha hγ).mul_const (R * S)
  have hest' : ∀ m,
      D ≤ ((1 + G m * a) * G (m + 1) ^ (-γ)) * (R * S) := by
    intro m
    simpa [mul_assoc] using hest m
  exact le_antisymm (ge_of_tendsto' hlim hest') hD

private lemma exists_index_with_adjacent_bounds
    (G : ℕ → ℝ) (_hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    {N : ℕ} {x : ℝ} (hNx : G N < x) :
    ∃ m ≥ N, G m < x ∧ x ≤ G (m + 1) := by
  obtain ⟨n, hnN, hxn⟩ :=
    Filter.exists_le_of_tendsto_atTop hG_tendsto (N + 1) x
  let p : ℕ → Prop := fun k ↦ N + 1 ≤ k ∧ x ≤ G k
  have hp : ∃ k, p k := ⟨n, hnN, hxn⟩
  let n₀ := Nat.find hp
  have hn₀ : p n₀ := Nat.find_spec hp
  let m := n₀ - 1
  refine ⟨m, by omega, ?_, ?_⟩
  · by_contra hmx
    have hxm : x ≤ G m := le_of_not_gt hmx
    by_cases hmN : m = N
    · exact (not_le_of_gt hNx) (hmN ▸ hxm)
    · have hm_satisfies : p m := ⟨by omega, hxm⟩
      have hn₀m : n₀ ≤ m := Nat.find_min' hp hm_satisfies
      omega
  · have hm_succ : m + 1 = n₀ := by
      dsimp [m]
      omega
    rw [hm_succ]
    exact hn₀.2

private lemma holder_bound_of_discrete_estimates
    (G : ℕ → ℝ) (hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    {a R γ : ℝ} (ha : 0 < a) (hR : 0 < R) (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S d D : ℝ},
      0 ≤ S → 0 ≤ d → 0 ≤ D → D ≤ S →
      (∀ m, D ≤ (1 + G m * a) * (G (m + 1) ^ (-γ) * R * S) + G m * d) →
      D ≤ C * S ^ (1 / γ) * d ^ ((γ - 1) / γ) := by
  obtain ⟨N, _, hGN⟩ := Filter.exists_le_of_tendsto_atTop hG_tendsto 0 1
  let C := G N ^ (γ - 1) + R + a * R + 1
  have hGN_pos : 0 < G N := lt_of_lt_of_le zero_lt_one hGN
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro S d D hS hd hD hDS hest
  by_cases hd0 : d = 0
  · subst d
    have hD0 : D = 0 :=
      discrete_estimates_force_zero G hG_mono hG_tendsto ha hR hγ hS hD
        (by simpa using hest)
    rw [hD0]
    positivity
  by_cases hS0 : S = 0
  · have hD0 : D = 0 := le_antisymm (hS0 ▸ hDS) hD
    rw [hD0]
    positivity
  have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  have hS_pos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  let x := (S / d) ^ (1 / γ)
  have hx_pos : 0 < x := by
    dsimp [x]
    positivity
  have hx_gamma : x ^ γ = S / d := by
    dsimp [x]
    rw [← Real.rpow_mul (div_nonneg hS hd)]
    have hone : (1 / γ) * γ = 1 := by field_simp
    rw [hone, Real.rpow_one]
  have hx_neg_gamma : x ^ (-γ) * S = d := by
    rw [Real.rpow_neg hx_pos.le, hx_gamma]
    rw [inv_div]
    field_simp
  have hx_mul : x * d = S ^ (1 / γ) * d ^ ((γ - 1) / γ) := by
    dsimp [x]
    rw [Real.div_rpow hS hd]
    have hdpow : d / d ^ (1 / γ) = d ^ (1 - 1 / γ) := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one]
    rw [show S ^ (1 / γ) / d ^ (1 / γ) * d =
        S ^ (1 / γ) * (d / d ^ (1 / γ)) by ring, hdpow]
    congr 1
    field_simp
  by_cases hxN : x ≤ G N
  · have hxpow_le : x ^ (γ - 1) ≤ G N ^ (γ - 1) :=
      Real.rpow_le_rpow hx_pos.le hxN (sub_nonneg.mpr hγ.le)
    have hS_eq : S = x ^ (γ - 1) * (x * d) := by
      have hx_split : x ^ γ = x ^ (γ - 1) * x := by
        calc
          x ^ γ = x ^ ((γ - 1) + 1) := by ring_nf
          _ = x ^ (γ - 1) * x ^ (1 : ℝ) := Real.rpow_add hx_pos _ _
          _ = x ^ (γ - 1) * x := by rw [Real.rpow_one]
      calc
        S = (S / d) * d := by field_simp
        _ = x ^ γ * d := by rw [hx_gamma]
        _ = x ^ (γ - 1) * (x * d) := by rw [hx_split, mul_assoc]
    calc
      D ≤ S := hDS
      _ = x ^ (γ - 1) * (x * d) := hS_eq
      _ ≤ G N ^ (γ - 1) * (x * d) := by gcongr
      _ ≤ C * (x * d) := by
        gcongr
        dsimp [C]
        nlinarith [hR, mul_pos ha hR]
      _ = C * S ^ (1 / γ) * d ^ ((γ - 1) / γ) := by rw [hx_mul, mul_assoc]
  · have hNx : G N < x := lt_of_not_ge hxN
    obtain ⟨m, hmN, hGm, hxnext⟩ :=
      exists_index_with_adjacent_bounds G hG_mono hG_tendsto hNx
    have hGm_nonneg : 0 ≤ G m :=
      zero_le_one.trans (hGN.trans (hG_mono hmN))
    have hnext_pos : 0 < G (m + 1) := hx_pos.trans_le hxnext
    have hpow_le : G (m + 1) ^ (-γ) ≤ x ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hxnext
        (neg_nonpos.mpr (zero_lt_one.trans hγ).le)
    have hd_le_xd : d ≤ x * d := by
      have hx_one : 1 ≤ x := hGN.trans hNx.le
      nlinarith
    calc
      D ≤ (1 + G m * a) * (G (m + 1) ^ (-γ) * R * S) + G m * d := hest m
      _ ≤ (1 + x * a) * (x ^ (-γ) * R * S) + x * d := by gcongr
      _ = (1 + x * a) * (R * d) + x * d := by
        rw [show x ^ (-γ) * R * S = R * (x ^ (-γ) * S) by ring, hx_neg_gamma]
      _ ≤ (R + a * R + 1) * (x * d) := by nlinarith
      _ ≤ C * (x * d) := by
        gcongr
        dsimp [C]
        nlinarith [Real.rpow_nonneg hGN_pos.le (γ - 1)]
      _ = C * S ^ (1 / γ) * d ^ ((γ - 1) / γ) := by rw [hx_mul, mul_assoc]

private lemma phaseDistance_le_projection_estimate {I : Type*}
    (Φ : I → H) {B G₀ : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (W : Submodule 𝕜 H) [FiniteDimensional 𝕜 W]
    (hstable : has_lipschitz_SPR_on (𝕜 := 𝕜) (𝓐 hΦ.summable) G₀ (W : Set H))
    (f g : H) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
      (1 + G₀ * Real.sqrt B) *
          (‖f - W.orthogonalProjectionOnto f‖ + ‖g - W.orthogonalProjectionOnto g‖) +
        G₀ * ‖𝓐 hΦ.summable f - 𝓐 hΦ.summable g‖ := by
  let pf : W := W.orthogonalProjectionOnto f
  let pg : W := W.orthogonalProjectionOnto g
  have hf_measure : ‖𝓐 hΦ.summable (pf : H) - 𝓐 hΦ.summable f‖ ≤
      Real.sqrt B * ‖f - (pf : H)‖ := by
    calc
      ‖𝓐 hΦ.summable (pf : H) - 𝓐 hΦ.summable f‖ =
          ‖𝓐 hΦ.summable f - 𝓐 hΦ.summable (pf : H)‖ :=
        norm_sub_rev _ _
      _ ≤ Real.sqrt B * min_{‖ω : 𝕜‖ = 1} ‖f - ω • (pf : H)‖ :=
        (has_upper_phase_lipschitz_bound_magnitudeAnalysisOperator hΦ).2 _ _
      _ ≤ Real.sqrt B * ‖f - (pf : H)‖ := by
        gcongr
        simpa using phaseDistance_le_norm_sub_smul (𝕜 := 𝕜) f (pf : H) norm_one
  have hg_measure : ‖𝓐 hΦ.summable g - 𝓐 hΦ.summable (pg : H)‖ ≤
      Real.sqrt B * ‖g - (pg : H)‖ := by
    calc
      ‖𝓐 hΦ.summable g - 𝓐 hΦ.summable (pg : H)‖ ≤
          Real.sqrt B * min_{‖ω : 𝕜‖ = 1} ‖g - ω • (pg : H)‖ :=
        (has_upper_phase_lipschitz_bound_magnitudeAnalysisOperator hΦ).2 _ _
      _ ≤ Real.sqrt B * ‖g - (pg : H)‖ := by
        gcongr
        simpa using phaseDistance_le_norm_sub_smul (𝕜 := 𝕜) g (pg : H) norm_one
  have hmeasure : ‖𝓐 hΦ.summable (pf : H) - 𝓐 hΦ.summable (pg : H)‖ ≤
      Real.sqrt B * ‖f - (pf : H)‖ +
        ‖𝓐 hΦ.summable f - 𝓐 hΦ.summable g‖ +
          Real.sqrt B * ‖g - (pg : H)‖ := by
    calc
      ‖𝓐 hΦ.summable (pf : H) - 𝓐 hΦ.summable (pg : H)‖ ≤
          ‖𝓐 hΦ.summable (pf : H) - 𝓐 hΦ.summable f‖ +
            ‖𝓐 hΦ.summable f - 𝓐 hΦ.summable (pg : H)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖𝓐 hΦ.summable (pf : H) - 𝓐 hΦ.summable f‖ +
          (‖𝓐 hΦ.summable f - 𝓐 hΦ.summable g‖ +
            ‖𝓐 hΦ.summable g - 𝓐 hΦ.summable (pg : H)‖) := by
        gcongr
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith
  have hphase := phaseDistance_le_norm_sub_add_phaseDistance_add_norm_sub
    (𝕜 := 𝕜) f (pf : H) g (pg : H)
  have hlocal := hstable.2 pf pf.2 pg pg.2
  have hscaled := mul_le_mul_of_nonneg_left hmeasure hstable.1.le
  dsimp [pf, pg] at hphase hlocal hscaled ⊢
  nlinarith

private lemma phaseDistance_le_shifted_discrete_estimate {I : Type*}
    (Φ : I → H) {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (V : ℕ → Submodule 𝕜 H) [∀ m, FiniteDimensional 𝕜 (V m)]
    (G : ℕ → ℝ)
    (hG_stable : ∀ m, has_lipschitz_SPR_on (𝕜 := 𝕜)
      (𝓐 hΦ.summable) (G m) (V m : Set H))
    {γ R : ℝ} (f g : H)
    (hf : ∀ m, ‖f - (V m).orthogonalProjectionOnto f‖ ≤
      G (m + 1) ^ (-γ) * R * ‖f‖)
    (hg : ∀ m, ‖g - (V m).orthogonalProjectionOnto g‖ ≤
      G (m + 1) ^ (-γ) * R * ‖g‖)
    (m : ℕ) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
      (1 + G (m + 1) * Real.sqrt B) *
          (G (m + 2) ^ (-γ) * R * (‖f‖ + ‖g‖)) +
        G (m + 1) * ‖𝓐 hΦ.summable f - 𝓐 hΦ.summable g‖ := by
  have hproj := phaseDistance_le_projection_estimate Φ hΦ (V (m + 1)) (hG_stable (m + 1)) f g
  have herr :
      ‖f - (V (m + 1)).orthogonalProjectionOnto f‖ +
          ‖g - (V (m + 1)).orthogonalProjectionOnto g‖ ≤
        G (m + 2) ^ (-γ) * R * (‖f‖ + ‖g‖) := by
    calc
      _ ≤ G (m + 2) ^ (-γ) * R * ‖f‖ + G (m + 2) ^ (-γ) * R * ‖g‖ :=
        add_le_add (by simpa [Nat.add_assoc] using hf (m + 1))
          (by simpa [Nat.add_assoc] using hg (m + 1))
      _ = _ := by ring
  have hfactor : 0 ≤ 1 + G (m + 1) * Real.sqrt B := by
    have := (hG_stable (m + 1)).1
    positivity
  exact hproj.trans (add_le_add (mul_le_mul_of_nonneg_left herr hfactor) (le_refl _))

/-- Vectors that are approximated sufficiently rapidly by finite-dimensional subspaces
satisfy a Hölder stability estimate for magnitude measurements. -/
theorem holder_stability_on_approximable_vectors {I : Type*}
    (Φ : I → H) {B : ℝ}
    (hΦ : is_upper_frame_bound (𝕜 := 𝕜) B Φ)
    (V : ℕ → Submodule 𝕜 H) [∀ m, FiniteDimensional 𝕜 (V m)]
    (G : ℕ → ℝ) (hG_mono : Monotone G)
    (hG_tendsto : Filter.Tendsto G Filter.atTop Filter.atTop)
    (hG_stable : ∀ m, does_lipschitz_SPR_on_with (𝕜 := 𝕜) Φ (G m) (V m : Set H))
    {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) :
    let 𝓑 : Set H := {f | ∀ m,
      ‖f - (V m).orthogonalProjectionOnto f‖ ≤
        G (m + 1) ^ (-γ) * R * ‖f‖}
    does_gamma_holder_SPR_on_with (𝕜 := 𝕜) Φ ((γ - 1) / γ) 𝓑 := by
  dsimp only
  let G' : ℕ → ℝ := fun m ↦ G (m + 1)
  have hG'_mono : Monotone G' := fun _ _ hmn ↦ hG_mono (Nat.add_le_add_right hmn 1)
  have hG'_tendsto : Filter.Tendsto G' Filter.atTop Filter.atTop :=
    hG_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
  have hsqrt : 0 < Real.sqrt B := Real.sqrt_pos.2 hΦ.pos
  obtain ⟨C, hC, hholder⟩ :=
    holder_bound_of_discrete_estimates G' hG'_mono hG'_tendsto hsqrt hR hγ
  have hγ₀ : 0 < γ := zero_lt_one.trans hγ
  have hexp : 1 - (γ - 1) / γ = 1 / γ := by field_simp; ring
  refine ⟨C, hΦ.summable, hC, div_pos (sub_pos.2 hγ) hγ₀, (div_le_one hγ₀).2 (by linarith),
    fun f hf g hg ↦ ?_⟩
  rw [hexp, mul_right_comm]
  apply hholder (add_nonneg (norm_nonneg f) (norm_nonneg g))
  · exact norm_nonneg _
  · exact phaseDistance_nonneg f g
  · calc
      min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ ‖f - (1 : 𝕜) • g‖ :=
        phaseDistance_le_norm_sub_smul (f := f) (g := g) norm_one
      _ ≤ ‖f‖ + ‖g‖ := by simpa using norm_sub_le f g
  · intro m
    simpa [G', Nat.add_assoc] using
      phaseDistance_le_shifted_discrete_estimate Φ hΦ V G
        (fun m ↦ (does_lipschitz_SPR_on_with_iff hΦ.summable _ _).1 (hG_stable m)) f g hf hg m

end PhaseRetrieval.InnerProductMeasurements
