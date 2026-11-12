/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen, Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.Basic
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Phase distance

The distance between vectors in a real or complex normed space, up to multiplication by a
unimodular scalar, together with its basic properties and continuity. The global notation
`min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖` denotes this attained minimum.
-/

namespace PhaseRetrieval

variable {𝕜 E : Type*}
variable [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The phase distance between two vectors is the infimum of the distances from one to
any phase equivalent vector. -/
noncomputable def phaseDistance (f g : E) : ℝ :=
  sInf {d : ℝ | ∃ α : 𝕜, ‖α‖ = 1 ∧ d = ‖f - α • g‖}

/-- Global notation for phase distance, with an explicit scalar field and a bound unit scalar. -/
syntax:max (name := phaseDistanceMinimum) "min_{" "‖" ident ppSpace ":" ppSpace term "‖"
    ppSpace "=" ppSpace num "}" ppSpace term:51 : term

open Lean Elab Term Meta in
/-- Interprets the minimum notation as phase distance when its body is `‖f - ω • g‖`. -/
@[term_elab phaseDistanceMinimum]
private meta def elabPhaseDistanceMinimum : TermElab := fun stx expectedType? ↦ do
  let `(min_{‖$ω:ident : $𝕜‖ = 1} $body) := stx | throwUnsupportedSyntax
  let fn ← elabTerm (← `(fun ($ω:ident : $𝕜) ↦ ($body : ℝ))) none
  let fn ← instantiateMVars fn
  let .lam _ scalar bodyExpr _ := fn | throwUnsupportedSyntax
  unless bodyExpr.isAppOfArity ``Norm.norm 3 do throwUnsupportedSyntax
  let diff := bodyExpr.getArg! 2
  unless diff.isAppOfArity ``HSub.hSub 6 do throwUnsupportedSyntax
  let f := diff.getArg! 4
  let product := diff.getArg! 5
  unless product.isAppOfArity ``HSMul.hSMul 6 do throwUnsupportedSyntax
  let c := product.getArg! 4
  let g := product.getArg! 5
  unless c == .bvar 0 && !f.hasLooseBVars && !g.hasLooseBVars do throwUnsupportedSyntax
  let result ← mkAppOptM ``phaseDistance
    #[some scalar, none, none, none, none, some f, some g]
  ensureHasType expectedType? result

open Lean PrettyPrinter.Delaborator SubExpr in
/-- Prints phase distance using a fresh unit-scalar binder and the explicit scalar field. -/
@[app_delab phaseDistance]
private meta def delabPhaseDistance : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    guard <| (← getExpr).isAppOfArity ``phaseDistance 7
    let 𝕜 ← withNaryArg 0 delab
    let f ← withNaryArg 5 delab
    let g ← withNaryArg 6 delab
    let mut name ← getUnusedName `ω (← getExpr)
    while [𝕜.raw, f.raw, g.raw].any (fun stx ↦
        (stx.find? fun s ↦ s.isIdent && s.getId.eraseMacroScopes == name).isSome) do
      name := name.appendAfter "'"
    let ω := mkIdent name
    `(min_{‖$ω:ident : $𝕜‖ = 1} ‖$f - $ω • $g‖)

/-- The phase distance between two vectors is non-negative. -/
theorem phaseDistance_nonneg (f g : E) :
    0 ≤ min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ := by
  unfold phaseDistance
  apply Real.sInf_nonneg
  rintro d ⟨α, hα, rfl⟩
  exact norm_nonneg _

/-- Phase distance is bounded by the distance to any unimodular scalar multiple. -/
theorem phaseDistance_le_norm_sub_smul (f g : E) {α : 𝕜} (hα : ‖α‖ = 1) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ ‖f - α • g‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨α, hα, rfl⟩
    exact norm_nonneg _
  · exact ⟨α, hα, rfl⟩

/-- Phase distance is bounded by the norm of the difference. -/
theorem phaseDistance_le_norm_sub (f g : E) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ ‖f - g‖ := by
  simpa only [one_smul] using
    phaseDistance_le_norm_sub_smul (𝕜 := 𝕜) f g (α := 1) norm_one

/-- The phase distance from a vector to itself is zero. -/
@[simp] theorem phaseDistance_self (f : E) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • f‖ = 0 := by
  exact le_antisymm
    (by simpa only [sub_self, norm_zero] using phaseDistance_le_norm_sub (𝕜 := 𝕜) f f)
    (phaseDistance_nonneg f f)

/-- The phase distance is attained by a unimodular scalar multiple. -/
theorem exists_phaseDistance_eq_norm_sub_smul (f g : E) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = ‖f - α • g‖ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨α, hα, hmin⟩ := (isCompact_sphere (0 : 𝕜) 1).exists_isMinOn
    ⟨1, by simp only [Metric.mem_sphere, dist_zero_right, norm_one]⟩
    (f := fun α : 𝕜 ↦ ‖f - α • g‖)
    (continuous_const.sub (continuous_id.smul continuous_const)).norm.continuousOn
  simp only [Metric.mem_sphere, dist_zero_right] at hα
  refine ⟨α, hα, le_antisymm (phaseDistance_le_norm_sub_smul f g hα) ?_⟩
  apply le_csInf
  · exact ⟨‖f - α • g‖, α, hα, rfl⟩
  · rintro d ⟨β, hβ, rfl⟩
    exact hmin (by simpa only [Metric.mem_sphere, dist_zero_right] using hβ)

/-- Two vectors have zero phase distance exactly when they are phase equivalent. -/
@[simp] theorem phaseDistance_eq_zero_iff (f g : E) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = 0 ↔ phase_equivalent (𝕜 := 𝕜) f g := by
  constructor
  · intro h
    obtain ⟨α, hα, hfg⟩ := exists_phaseDistance_eq_norm_sub_smul (𝕜 := 𝕜) f g
    exact ⟨α, hα, sub_eq_zero.mp (norm_eq_zero.mp (hfg.symm.trans h))⟩
  · rintro ⟨α, hα, hfg⟩
    exact le_antisymm
      (by simpa only [hfg, sub_self, norm_zero] using phaseDistance_le_norm_sub_smul f g hα)
      (phaseDistance_nonneg f g)

/-- Phase distance is symmetric. -/
theorem phaseDistance_comm (f g : E) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = min_{‖ω : 𝕜‖ = 1} ‖g - ω • f‖ := by
  suffices h : ∀ f g : E, min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ min_{‖ω : 𝕜‖ = 1} ‖g - ω • f‖ from
    le_antisymm (h f g) (h g f)
  intro f g
  obtain ⟨α, hα, hfg⟩ := exists_phaseDistance_eq_norm_sub_smul (𝕜 := 𝕜) g f
  have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
  calc
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ ‖f - α⁻¹ • g‖ :=
      phaseDistance_le_norm_sub_smul f g (by rw [norm_inv, hα, inv_one])
    _ = ‖α • (f - α⁻¹ • g)‖ := by rw [norm_smul, hα, one_mul]
    _ = min_{‖ω : 𝕜‖ = 1} ‖g - ω • f‖ := by
      rw [smul_sub, smul_inv_smul₀ hα0, norm_sub_rev, hfg]

private lemma exists_norm_sub_phase_eq (a b : 𝕜) :
    ∃ τ : 𝕜, ‖τ‖ = 1 ∧ ‖a - τ * b‖ = |‖a‖ - ‖b‖| := by
  obtain ⟨α, hα, ha⟩ := RCLike.exists_norm_eq_mul_self a
  obtain ⟨β, hβ, hb⟩ := RCLike.exists_norm_eq_mul_self b
  refine ⟨α⁻¹ * β, by rw [norm_mul, norm_inv, hα, hβ, inv_one, one_mul], ?_⟩
  calc
    _ = ‖α * (a - α⁻¹ * β * b)‖ := by rw [norm_mul, hα, one_mul]
    _ = ‖(↑‖a‖ : 𝕜) - ↑‖b‖‖ := by
      rw [mul_sub, ← mul_assoc α, ← mul_assoc α,
        mul_inv_cancel₀ (norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)), one_mul, ← ha, ← hb]
    _ = _ := by rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]

/-- Phase distance between scalar multiples of one vector is bounded by the difference
of the scalar norms times the vector norm. -/
theorem phaseDistance_smul_le (a b : 𝕜) (u : E) :
    min_{‖ω : 𝕜‖ = 1} ‖a • u - ω • (b • u)‖ ≤ |‖a‖ - ‖b‖| * ‖u‖ := by
  obtain ⟨τ, hτ, hab⟩ := exists_norm_sub_phase_eq a b
  simpa only [← mul_smul, ← sub_smul, norm_smul, hab] using
    phaseDistance_le_norm_sub_smul (a • u) (b • u) hτ

/-- The phase distance from a vector to zero is its norm. -/
@[simp] theorem phaseDistance_zero_right (f : E) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • (0 : E)‖ = ‖f‖ := by
  apply le_antisymm
  · simpa only [sub_zero] using phaseDistance_le_norm_sub (𝕜 := 𝕜) f 0
  · unfold phaseDistance
    apply le_csInf
    · exact ⟨‖f‖, 1, norm_one, by rw [smul_zero, sub_zero]⟩
    · rintro d ⟨α, hα, rfl⟩
      rw [smul_zero, sub_zero]

/-- The phase distance from zero to a vector is its norm. -/
@[simp] theorem phaseDistance_zero_left (f : E) :
    min_{‖ω : 𝕜‖ = 1} ‖(0 : E) - ω • f‖ = ‖f‖ := by
  rw [phaseDistance_comm, phaseDistance_zero_right]

/-- Perturbing either vector changes phase distance by at most the corresponding norm
distances. -/
theorem phaseDistance_le_norm_sub_add_phaseDistance_add_norm_sub
    (f f' g g' : E) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤
      ‖f - f'‖ + (min_{‖ω : 𝕜‖ = 1} ‖f' - ω • g'‖) + ‖g - g'‖ := by
  have haux : (min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖) - (‖f - f'‖ + ‖g - g'‖) ≤
      min_{‖ω : 𝕜‖ = 1} ‖f' - ω • g'‖ := by
    change (min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖) - (‖f - f'‖ + ‖g - g'‖) ≤
      sInf {d : ℝ | ∃ α : 𝕜, ‖α‖ = 1 ∧ d = ‖f' - α • g'‖}
    apply le_csInf
    · exact ⟨‖f' - g'‖, 1, norm_one, by simp only [one_smul]⟩
    · rintro d ⟨α, hα, rfl⟩
      have hphase := phaseDistance_le_norm_sub_smul (𝕜 := 𝕜) f g hα
      have hnorm : ‖f - α • g‖ ≤ ‖f - f'‖ + ‖f' - α • g'‖ + ‖g - g'‖ := by
        simpa only [dist_eq_norm, ← smul_sub, norm_smul, hα, one_mul,
          norm_sub_rev g' g] using dist_triangle4 f f' (α • g') (α • g)
      linarith
  linarith

/-- Phase distance is jointly continuous in its two vector arguments. -/
theorem continuous_phaseDistance :
    Continuous (fun p : E × E ↦ min_{‖ω : 𝕜‖ = 1} ‖p.1 - ω • p.2‖) := by
  apply (LipschitzWith.of_le_add_mul (2 : NNReal) ?_).continuous
  intro x y
  simpa only [NNReal.coe_ofNat, dist_eq_norm] using
    (phaseDistance_le_norm_sub_add_phaseDistance_add_norm_sub
      (𝕜 := 𝕜) x.1 y.1 x.2 y.2).trans
      (by linarith [show ‖x.1 - y.1‖ ≤ ‖x - y‖ from norm_fst_le (x - y),
        show ‖x.2 - y.2‖ ≤ ‖x - y‖ from norm_snd_le (x - y)])

end PhaseRetrieval
