/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen
-/
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Polyanalytic functions

A function `U : ℂ → ℂ` is polyanalytic of order `n` if it is a polynomial of degree less than `n`
in `conj z` with entire coefficients, `U z = ∑_{k < n} conj z ^ k * a_k z`. The coefficients are
uniquely determined by `U`. Polyanalytic functions of order `1` are the entire functions, and the
class is closed under sums, scalar multiples and products, where orders `n` and `m` give order
`n + m - 1`.
The translation-invariant derivative `F' - α * conj z * F` of an entire function `F`, written
`𝓓 α F`, is polyanalytic of order `2`.
-/

open scoped ComplexConjugate

namespace PhaseRetrieval

/-- A function is polyanalytic of order `n` if it has degree less than `n` in `conj z`, that is,
`U z = ∑_{k < n} conj z ^ k * a_k z` for entire functions `a_k` (equivalently `∂̄ⁿ U = 0`). -/
def is_polyanalytic (n : ℕ) (U : ℂ → ℂ) : Prop :=
  ∃ a : Fin n → ℂ → ℂ, (∀ k, Differentiable ℂ (a k)) ∧
    ∀ z, U z = ∑ k : Fin n, conj z ^ (k : ℕ) * a k z

/-- The translation-invariant derivative `F' - α * conj z * F` of a function `F : ℂ → ℂ`. -/
noncomputable def fockDeriv (α : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv F z - α * conj z * F z

/-- Scoped notation for the translation-invariant derivative. -/
scoped notation "𝓓" => fockDeriv

/-- If `∑ conj z ^ k * c_k z` vanishes identically, then so does `∑ (z - 2 i t) ^ k * c_k z` for
every real `t`: it is entire and vanishes on the line `Im z = t`, where `conj z = z - 2 i t`. -/
private lemma sum_sub_pow_mul_eq_zero {n : ℕ} {c : Fin n → ℂ → ℂ} (hc : ∀ k, Differentiable ℂ (c k))
    (h : ∀ z, ∑ k : Fin n, conj z ^ (k : ℕ) * c k z = 0) (t : ℝ) (z : ℂ) :
    ∑ k : Fin n, (z - 2 * t * Complex.I) ^ (k : ℕ) * c k z = 0 := by
  set H : ℂ → ℂ := fun z ↦ ∑ k : Fin n, (z - 2 * t * Complex.I) ^ (k : ℕ) * c k z
  have hH : Differentiable ℂ H := Differentiable.fun_sum fun k _ ↦
    Differentiable.mul ((differentiable_id.sub_const _).pow _) (hc k)
  have hline (s : ℝ) : H (s + t * Complex.I) = 0 := by
    rw [← h (s + t * Complex.I)]
    refine Fintype.sum_congr _ _ fun k ↦ ?_
    congr 2
    apply Complex.ext
    · simp
    · simp
      ring
  have hT : Filter.Tendsto (fun s : ℝ ↦ (s : ℂ) + t * Complex.I) (nhdsWithin 0 {0}ᶜ)
      (nhdsWithin (t * Complex.I) {t * Complex.I}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun s : ℝ ↦ (s : ℂ) + t * Complex.I := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (f := H)
    (fun w _ ↦ hH.analyticAt w) isPreconnected_univ (Set.mem_univ _)
    (hT.frequently (Filter.Frequently.of_forall hline)) (Set.mem_univ z)

private lemma eq_zero_of_sum_conj_pow_mul_eq_zero {n : ℕ} {c : Fin n → ℂ → ℂ}
    (hc : ∀ k, Differentiable ℂ (c k)) (h : ∀ z, ∑ k : Fin n, conj z ^ (k : ℕ) * c k z = 0) :
    c = 0 := by
  funext k z
  -- The polynomial `∑ c_j z X ^ j` vanishes at the infinitely many points `z - 2 i t`.
  set p : Polynomial ℂ := ∑ j : Fin n, Polynomial.C (c j z) * Polynomial.X ^ (j : ℕ)
  have hinj : Function.Injective fun t : ℝ ↦ z - 2 * t * Complex.I := fun t₁ t₂ ht ↦ by
    simpa using congrArg Complex.im ht
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ((Set.infinite_range_of_injective hinj).mono ?_)
    rintro _ ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, p, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← sum_sub_pow_mul_eq_zero hc h t z]
    exact Fintype.sum_congr _ _ fun j ↦ mul_comm _ _
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using
    congrArg (Polynomial.coeff · (k : ℕ)) hp

/-- The entire coefficients of a polyanalytic function are uniquely determined. -/
theorem eq_of_sum_conj_pow_mul_eq {n : ℕ} {a b : Fin n → ℂ → ℂ} (ha : ∀ k, Differentiable ℂ (a k))
    (hb : ∀ k, Differentiable ℂ (b k))
    (h : ∀ z, ∑ k : Fin n, conj z ^ (k : ℕ) * a k z = ∑ k : Fin n, conj z ^ (k : ℕ) * b k z) :
    a = b := by
  have hz := eq_zero_of_sum_conj_pow_mul_eq_zero (c := a - b)
    (fun k ↦ Differentiable.sub (ha k) (hb k)) fun z ↦ by
      simp [mul_sub, Finset.sum_sub_distrib, h z]
  exact sub_eq_zero.mp hz

/-- Polyanalytic functions are continuous. -/
theorem continuous_of_is_polyanalytic {n : ℕ} {U : ℂ → ℂ} (hU : is_polyanalytic n U) :
    Continuous U := by
  obtain ⟨a, ha, hU⟩ := hU
  rw [show U = fun z ↦ ∑ k : Fin n, conj z ^ (k : ℕ) * a k z from funext hU]
  exact continuous_finsetSum _ fun k _ ↦ (Complex.continuous_conj.pow _).mul (ha k).continuous

/-- The polyanalytic functions of order `1` are the entire functions. -/
theorem is_polyanalytic_one_iff {U : ℂ → ℂ} : is_polyanalytic 1 U ↔ Differentiable ℂ U := by
  constructor
  · rintro ⟨a, ha, hU⟩
    have : U = a 0 := funext fun z ↦ by simpa using hU z
    exact this ▸ ha 0
  · intro hU
    exact ⟨fun _ ↦ U, fun _ ↦ hU, fun z ↦ by simp⟩

/-- A polyanalytic function of order `n` is polyanalytic of every order `m ≥ n`. -/
theorem is_polyanalytic_of_le {n m : ℕ} {U : ℂ → ℂ} (hnm : n ≤ m) (hU : is_polyanalytic n U) :
    is_polyanalytic m U := by
  obtain ⟨a, ha, hU⟩ := hU
  refine ⟨fun k ↦ if h : (k : ℕ) < n then a ⟨k, h⟩ else 0, fun k ↦ ?_, fun z ↦ ?_⟩
  · dsimp only
    split_ifs
    exacts [ha _, differentiable_const 0]
  set f : ℕ → ℂ := fun k ↦ conj z ^ k * if h : k < n then a ⟨k, h⟩ z else 0
  have hf (k : Fin n) : conj z ^ (k : ℕ) * a k z = f k := by simp [f]
  rw [hU z, Fintype.sum_congr _ _ hf, Fin.sum_univ_eq_sum_range f,
    Finset.sum_subset (Finset.range_subset_range.mpr hnm) fun k _ hk ↦ ?_]
  · exact (Fin.sum_univ_eq_sum_range f m).symm.trans (Fintype.sum_congr _ _ fun k ↦ by
      dsimp only
      split_ifs <;> simp [f, *])
  · simp [f, Finset.mem_range.not.mp hk]

/-- Polyanalytic functions of order `n` are closed under addition. -/
theorem is_polyanalytic_add {n : ℕ} {U V : ℂ → ℂ} (hU : is_polyanalytic n U)
    (hV : is_polyanalytic n V) : is_polyanalytic n (U + V) := by
  obtain ⟨a, ha, hU⟩ := hU
  obtain ⟨b, hb, hV⟩ := hV
  exact ⟨fun k ↦ a k + b k, fun k ↦ Differentiable.add (ha k) (hb k), fun z ↦ by
    simp [hU z, hV z, mul_add, Finset.sum_add_distrib]⟩

/-- Polyanalytic functions of order `n` are closed under scalar multiplication. -/
theorem is_polyanalytic_const_smul {n : ℕ} {U : ℂ → ℂ} (c : ℂ) (hU : is_polyanalytic n U) :
    is_polyanalytic n (c • U) := by
  obtain ⟨a, ha, hU⟩ := hU
  exact ⟨fun k ↦ c • a k, fun k ↦ Differentiable.const_smul (ha k) c, fun z ↦ by
    simp [hU z, Finset.mul_sum, mul_left_comm]⟩

/-- The product of polyanalytic functions of orders `n` and `m` is polyanalytic of order
`n + m - 1`. -/
theorem is_polyanalytic_mul {n m : ℕ} {U V : ℂ → ℂ} (hU : is_polyanalytic n U)
    (hV : is_polyanalytic m V) : is_polyanalytic (n + m - 1) (U * V) := by
  obtain ⟨a, ha, hU⟩ := hU
  obtain ⟨b, hb, hV⟩ := hV
  -- The coefficient of `conj z ^ k` collects the products `a i * b j` with `i + j = k`.
  set g : Fin n × Fin m → Fin (n + m - 1) := fun x ↦
    ⟨x.1 + x.2, by have := x.1.isLt; have := x.2.isLt; omega⟩
  refine ⟨fun k z ↦ ∑ x ∈ Finset.univ.filter (g · = k), a x.1 z * b x.2 z, fun k ↦
    Differentiable.fun_sum fun x _ ↦ Differentiable.mul (ha x.1) (hb x.2), fun z ↦ ?_⟩
  calc (U * V) z
      = ∑ x : Fin n × Fin m, conj z ^ ((g x : Fin (n + m - 1)) : ℕ) * (a x.1 z * b x.2 z) := by
        rw [Pi.mul_apply, hU z, hV z, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        refine Fintype.sum_congr _ _ fun x ↦ ?_
        simp only [g, pow_add]
        ring
    _ = _ := by
        rw [← Finset.sum_fiberwise Finset.univ g]
        refine Fintype.sum_congr _ _ fun k ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]

/-- The translation-invariant derivative `F' - α * conj z * F` of an entire function is
polyanalytic of order `2`. -/
theorem is_polyanalytic_fockDeriv (α : ℝ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    is_polyanalytic 2 (𝓓 α F) := by
  refine ⟨![deriv F, fun z ↦ -α * F z], fun k ↦ ?_, fun z ↦ ?_⟩
  · fin_cases k
    · exact fun z ↦ (hF.analyticAt z).deriv.differentiableAt
    · exact Differentiable.const_mul hF (-α : ℂ)
  · simp [fockDeriv, Fin.sum_univ_two]
    ring

end PhaseRetrieval
