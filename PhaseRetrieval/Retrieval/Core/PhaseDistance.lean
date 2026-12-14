/-
Copyright (c) 2026 Steffen Carstensen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steffen Carstensen, Jesús Illescas-Fiorito
-/
import PhaseRetrieval.Retrieval.Core.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas
import BanLat.QuasiNormed.Topology

/-!
# Phase distance

This file introduces the usual phase distance in real or complex quasi-seminormed spaces.

It establishes that:
* For homogeneous quasi-norms, zero phase distance characterizes phase equivalence.
* Over the real scalars, phase distance equals `min ‖f - g‖ ‖f + g‖` and is always attained.
* If `α ↦ ‖f - α • g‖` is lower semicontinuous on the unit sphere of `𝕜`, the infimum is
attained; this is always the case on normed spaces.
* A linear map with a lower or an upper norm bound rescales phase distance by at most that
bound.
* Phase distance is jointly continuous when the homogeneous quasi-seminorm is continuous in
its induced topology, which is always the case on normed spaces.

We also introduce the notations:
* `inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖` for `phaseDistance 𝕜 f g`.
* `min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖` denotes the same quantity, but requires
`IsPhaseDistanceAttained 𝕜 E`, that is, requires showing that the infimum is actually attained.
-/

namespace PhaseRetrieval

variable {𝕜 E : Type*}
variable [RCLike 𝕜]

section QuasiSeminorm

variable [AddCommGroup E] [Module 𝕜 E] [Norm E]

variable (𝕜) in
/-- The phase distance between `f` and `g` is the infimum of the distances between `f`
and `α • g` for every `α ∈ 𝕜` with `‖α‖ = 1`. -/
@[nolint unusedArguments]
noncomputable def phaseDistance [IsQuasiSeminorm E] (f g : E) : ℝ :=
  -- The quasi-seminorm assumption is unused in the body: the phase-distance notation passes it
  -- on to `IsPhaseDistanceAttained` to decide between `inf` and `min`.
  sInf {d : ℝ | ∃ α : 𝕜, ‖α‖ = 1 ∧ d = ‖f - α • g‖}

end QuasiSeminorm

/-- For every pair `f g : E`, a scalar of modulus one realizes the infimum defining
`phaseDistance 𝕜 f g`. -/
class IsPhaseDistanceAttained (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Norm E] [IsQuasiSeminorm E] : Prop where
  /-- A scalar `α` of modulus one minimizes `‖f - α • g‖` for the given vectors `f` and `g`. -/
  exists_eq_norm_sub_smul (f g : E) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ phaseDistance 𝕜 f g = ‖f - α • g‖

/-- The notation `inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖` denotes `phaseDistance 𝕜 f g`
without an attainment assumption. -/
syntax:max (name := phaseDistanceInfimum) "inf_{" "‖" ident ppSpace ":" ppSpace term "‖"
    ppSpace "=" ppSpace num "}" ppSpace term:51 : term

/-- The notation `min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖` denotes `phaseDistance 𝕜 f g`
and requires `IsPhaseDistanceAttained 𝕜 E`. -/
syntax:max (name := phaseDistanceMinimum) "min_{" "‖" ident ppSpace ":" ppSpace term "‖"
    ppSpace "=" ppSpace num "}" ppSpace term:51 : term

open Lean in
private meta def phaseDistanceAttainmentType (e : Expr) : Expr :=
  mkAppN (mkConst ``IsPhaseDistanceAttained e.getAppFn.constLevels!) (e.getAppArgs.extract 0 7)

open Lean Elab Term Meta in
/-- Elaborates both phase-distance notations, checking attainment for minimum notation. -/
@[term_elab phaseDistanceMinimum, term_elab phaseDistanceInfimum]
private meta def elabPhaseDistance : TermElab := fun stx expectedType? ↦ do
  let (ω, 𝕜, body, isMinimum) ← match stx with
    | `(min_{‖$ω:ident : $𝕜‖ = 1} $body) => pure (ω, 𝕜, body, true)
    | `(inf_{‖$ω:ident : $𝕜‖ = 1} $body) => pure (ω, 𝕜, body, false)
    | _ => throwUnsupportedSyntax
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
    #[some scalar, none, none, none, none, none, none, some f, some g]
  let result ← instantiateMVars result
  if isMinimum then
    unless (← synthInstance? (phaseDistanceAttainmentType result)).isSome do
      throwError "Minimum notation requires an `IsPhaseDistanceAttained` instance; use \
        infimum notation or provide an attainment instance."
  ensureHasType expectedType? result

open Lean PrettyPrinter.Delaborator SubExpr in
/-- Prints minimum notation when attainment is available, and infimum notation otherwise. -/
@[app_delab phaseDistance]
private meta def delabPhaseDistance : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    guard <| (← getExpr).isAppOfArity ``phaseDistance 9
    let e ← getExpr
    let attained ← (withoutModifyingState
      (Lean.Meta.synthInstance? (phaseDistanceAttainmentType e)) : MetaM (Option Expr))
    let 𝕜 ← withNaryArg 0 delab
    let f ← withNaryArg 7 delab
    let g ← withNaryArg 8 delab
    let mut name ← getUnusedName `ω (← getExpr)
    while [𝕜.raw, f.raw, g.raw].any (fun stx ↦
        (stx.find? fun s ↦ s.isIdent && s.getId.eraseMacroScopes == name).isSome) do
      name := name.appendAfter "'"
    let ω := mkIdent name
    if attained.isSome then
      `(min_{‖$ω:ident : $𝕜‖ = 1} ‖$f - $ω • $g‖)
    else
      `(inf_{‖$ω:ident : $𝕜‖ = 1} ‖$f - $ω • $g‖)

section QuasiSeminorm

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiSeminorm E]

/-- The phase distance between two vectors is always non-negative. -/
theorem phaseDistance_nonneg (f g : E) :
    0 ≤ inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ := by
  unfold phaseDistance
  apply Real.sInf_nonneg
  rintro d ⟨α, hα, rfl⟩
  exact IsQuasiSeminorm.norm_nonneg _

/-- Phase distance is bounded by the distance to any unimodular scalar multiple. -/
theorem phaseDistance_le_norm_sub_smul (f g : E) {α : 𝕜} (hα : ‖α‖ = 1) :
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ ‖f - α • g‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨α, hα, rfl⟩
    exact IsQuasiSeminorm.norm_nonneg _
  · exact ⟨α, hα, rfl⟩

/-- Phase distance is bounded by the norm of the difference. -/
theorem phaseDistance_le_norm_sub (f g : E) :
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ ‖f - g‖ := by
  simpa only [one_smul] using
    phaseDistance_le_norm_sub_smul (𝕜 := 𝕜) f g (α := 1) norm_one

/-- The phase distance from a vector to itself is zero. -/
@[simp] theorem phaseDistance_self (f : E) :
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • f‖ = 0 :=
  le_antisymm
    (by simpa only [sub_self, IsQuasiSeminorm.norm_zero] using
      phaseDistance_le_norm_sub (𝕜 := 𝕜) f f)
    (phaseDistance_nonneg f f)

/-- The phase distance from a vector to zero is its norm. -/
@[simp] theorem phaseDistance_zero_right (f : E) :
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • (0 : E)‖ = ‖f‖ := by
  apply le_antisymm
  · simpa only [sub_zero] using phaseDistance_le_norm_sub (𝕜 := 𝕜) f 0
  · unfold phaseDistance
    apply le_csInf
    · exact ⟨‖f‖, 1, norm_one, by rw [smul_zero, sub_zero]⟩
    · rintro d ⟨α, hα, rfl⟩
      rw [smul_zero, sub_zero]

/-- The phase distance is attained by a unimodular scalar multiple whenever attainment
is available. -/
theorem exists_phaseDistance_eq_norm_sub_smul [IsPhaseDistanceAttained 𝕜 E] (f g : E) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = ‖f - α • g‖ :=
  IsPhaseDistanceAttained.exists_eq_norm_sub_smul f g

/-- If `α ↦ ‖f - α • g‖` is lower semicontinuous on the unit sphere of `𝕜`, the infimum
defining the phase distance is attained. -/
theorem exists_phaseDistance_eq_norm_sub_smul_of_lowerSemicontinuousOn (f g : E)
    (h : LowerSemicontinuousOn (fun α : 𝕜 ↦ ‖f - α • g‖) (Metric.sphere 0 1)) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = ‖f - α • g‖ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨α, hα, hmin⟩ := h.exists_isMinOn
    ⟨1, by simp only [Metric.mem_sphere, dist_zero_right, norm_one]⟩
    (isCompact_sphere (0 : 𝕜) 1)
  simp only [Metric.mem_sphere, dist_zero_right] at hα
  refine ⟨α, hα, le_antisymm (phaseDistance_le_norm_sub_smul f g hα) ?_⟩
  refine le_csInf ⟨‖f - α • g‖, α, hα, rfl⟩ ?_
  rintro d ⟨β, hβ, rfl⟩
  exact hmin (by simpa only [Metric.mem_sphere, dist_zero_right] using hβ)

/-- A homogeneous quasi-seminorm continuous in its induced topology attains phase distance. -/
theorem exists_phaseDistance_eq_norm_sub_smul_of_continuous_norm [NormSMulClass 𝕜 E]
    (h : @Continuous E ℝ (IsQuasiSeminorm.topology E) _ (fun x : E ↦ ‖x‖)) (f g : E) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = ‖f - α • g‖ := by
  let : TopologicalSpace E := IsQuasiSeminorm.topology E
  have : IsTopologicalAddGroup E :=
    (IsQuasiSeminorm.addGroupFilterBasis E).isTopologicalAddGroup
  apply exists_phaseDistance_eq_norm_sub_smul_of_lowerSemicontinuousOn
  exact (h.comp (continuous_const.sub (continuous_id.smul continuous_const))).continuousOn
    |>.lowerSemicontinuousOn

/-- Continuity of a homogeneous quasi-seminorm guarantees attainment of all phase distances. -/
theorem IsPhaseDistanceAttained.of_continuous_norm [NormSMulClass 𝕜 E]
    (h : @Continuous E ℝ (IsQuasiSeminorm.topology E) _ (fun x : E ↦ ‖x‖)) :
    IsPhaseDistanceAttained 𝕜 E where
  exists_eq_norm_sub_smul := exists_phaseDistance_eq_norm_sub_smul_of_continuous_norm h

/-- Phase-equivalent vectors have zero phase distance, even for a quasi-seminorm. -/
theorem phaseDistance_eq_zero_of_phaseEquivalent {f g : E}
    (h : PhaseEquivalent 𝕜 f g) : inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = 0 := by
  rcases h with ⟨α, hα, hfg⟩
  exact le_antisymm
    (by simpa only [hfg, sub_self, IsQuasiSeminorm.norm_zero] using
      phaseDistance_le_norm_sub_smul f g hα)
    (phaseDistance_nonneg f g)

/-- Phase distance is symmetric. -/
theorem phaseDistance_comm [NormSMulClass 𝕜 E] (f g : E) :
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = inf_{‖ω : 𝕜‖ = 1} ‖g - ω • f‖ := by
  have hle (f g : E) :
      inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ inf_{‖ω : 𝕜‖ = 1} ‖g - ω • f‖ := by
    refine le_csInf ⟨‖g - f‖, 1, norm_one, by rw [one_smul]⟩ ?_
    rintro d ⟨α, hα, rfl⟩
    have hα0 : α ≠ 0 := norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)
    calc
      inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ ‖f - α⁻¹ • g‖ :=
        phaseDistance_le_norm_sub_smul f g (by rw [norm_inv, hα, inv_one])
      _ = ‖α • (f - α⁻¹ • g)‖ := by rw [norm_smul, hα, one_mul]
      _ = ‖g - α • f‖ := by
        rw [smul_sub, smul_inv_smul₀ hα0, IsQuasiSeminorm.norm_sub_rev]
  exact le_antisymm (hle f g) (hle g f)

/-- Phase distance between scalar multiples of one vector is bounded by the absolute difference
of the scalar moduli times the vector norm. -/
theorem phaseDistance_smul_le [NormSMulClass 𝕜 E] (a b : 𝕜) (u : E) :
    inf_{‖ω : 𝕜‖ = 1} ‖a • u - ω • (b • u)‖ ≤ |‖a‖ - ‖b‖| * ‖u‖ := by
  have hab : ∃ τ : 𝕜, ‖τ‖ = 1 ∧ ‖a - τ * b‖ = |‖a‖ - ‖b‖| := by
    obtain ⟨α, hα, ha⟩ := RCLike.exists_norm_eq_mul_self a
    obtain ⟨β, hβ, hb⟩ := RCLike.exists_norm_eq_mul_self b
    refine ⟨α⁻¹ * β, by rw [norm_mul, norm_inv, hα, hβ, inv_one, one_mul], ?_⟩
    calc
      _ = ‖α * (a - α⁻¹ * β * b)‖ := by rw [norm_mul, hα, one_mul]
      _ = ‖(↑‖a‖ : 𝕜) - ↑‖b‖‖ := by
        rw [mul_sub, ← mul_assoc α, ← mul_assoc α,
          mul_inv_cancel₀ (norm_ne_zero_iff.mp (hα.trans_ne one_ne_zero)), one_mul, ← ha, ← hb]
      _ = _ := by rw [← RCLike.ofReal_sub, RCLike.norm_ofReal]
  obtain ⟨τ, hτ, hab⟩ := hab
  simpa only [← mul_smul, ← sub_smul, norm_smul, hab] using
    phaseDistance_le_norm_sub_smul (a • u) (b • u) hτ

/-- The phase distance from zero to a vector is its norm. -/
@[simp] theorem phaseDistance_zero_left [NormSMulClass 𝕜 E] (f : E) :
    inf_{‖ω : 𝕜‖ = 1} ‖(0 : E) - ω • f‖ = ‖f‖ := by
  rw [phaseDistance_comm, phaseDistance_zero_right]

end QuasiSeminorm

section LinearMap

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiSeminorm E]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Norm F] [IsQuasiSeminorm F]

/-- A linear map `T` with `a * ‖x‖ ≤ ‖T x‖` and `a > 0` shrinks phase distance by at most the
factor `a`. -/
theorem mul_phaseDistance_le_phaseDistance_map {T : E →ₗ[𝕜] F} {a : ℝ} (ha : 0 < a)
    (hT : ∀ x : E, a * ‖x‖ ≤ ‖T x‖) (f g : E) :
    a * inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ inf_{‖ω : 𝕜‖ = 1} ‖T f - ω • T g‖ := by
  refine le_csInf ⟨_, 1, norm_one, rfl⟩ ?_
  rintro d ⟨α, hα, rfl⟩
  rw [← map_smul, ← map_sub]
  exact (mul_le_mul_of_nonneg_left (phaseDistance_le_norm_sub_smul f g hα) ha.le).trans (hT _)

/-- A linear map `T` with `‖T x‖ ≤ b * ‖x‖` and `b > 0` enlarges phase distance by at most the
factor `b`. -/
theorem phaseDistance_map_le_mul {T : E →ₗ[𝕜] F} {b : ℝ} (hb : 0 < b)
    (hT : ∀ x : E, ‖T x‖ ≤ b * ‖x‖) (f g : E) :
    inf_{‖ω : 𝕜‖ = 1} ‖T f - ω • T g‖ ≤ b * inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ := by
  rw [← div_le_iff₀' hb]
  refine le_csInf ⟨_, 1, norm_one, rfl⟩ ?_
  rintro d ⟨α, hα, rfl⟩
  rw [div_le_iff₀' hb]
  exact (phaseDistance_le_norm_sub_smul _ _ hα).trans
    (by rw [← map_smul, ← map_sub]; exact hT _)

/-- A linear map `T` with `a * ‖x‖ ≤ ‖T x‖ ≤ b * ‖x‖` and `a, b > 0` satisfies the same
two-sided bounds for phase distance. -/
theorem mul_phaseDistance_le_phaseDistance_map_le_mul {T : E →ₗ[𝕜] F} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hTa : ∀ x : E, a * ‖x‖ ≤ ‖T x‖)
    (hTb : ∀ x : E, ‖T x‖ ≤ b * ‖x‖) (f g : E) :
    a * inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ inf_{‖ω : 𝕜‖ = 1} ‖T f - ω • T g‖ ∧
      inf_{‖ω : 𝕜‖ = 1} ‖T f - ω • T g‖ ≤ b * inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ :=
  ⟨mul_phaseDistance_le_phaseDistance_map ha hTa f g,
    phaseDistance_map_le_mul hb hTb f g⟩

/-- A linear map `T` with `‖T x‖ = ‖x‖` preserves phase distance. -/
theorem phaseDistance_map_eq_of_norm_map {T : E →ₗ[𝕜] F}
    (hT : ∀ x : E, ‖T x‖ = ‖x‖) (f g : E) :
    inf_{‖ω : 𝕜‖ = 1} ‖T f - ω • T g‖ = inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ := by
  have hTa (x : E) : 1 * ‖x‖ ≤ ‖T x‖ := by simpa only [one_mul] using (hT x).ge
  have hTb (x : E) : ‖T x‖ ≤ 1 * ‖x‖ := by simpa only [one_mul] using (hT x).le
  simpa only [one_mul] using
    le_antisymm (phaseDistance_map_le_mul zero_lt_one hTb f g)
      (mul_phaseDistance_le_phaseDistance_map zero_lt_one hTa f g)

end LinearMap

section Real

variable [AddCommGroup E] [Module ℝ E] [Norm E] [IsQuasiSeminorm E]

private lemma phaseDistance_real_eq_min_aux (f g : E) :
    inf_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ = min ‖f - g‖ ‖f + g‖ := by
  apply le_antisymm
  · refine le_min (phaseDistance_le_norm_sub f g) ?_
    simpa only [neg_one_smul, sub_neg_eq_add] using
      phaseDistance_le_norm_sub_smul (𝕜 := ℝ) f g (α := -1) (by norm_num)
  · refine le_csInf ⟨‖f - g‖, 1, norm_one, by rw [one_smul]⟩ ?_
    rintro d ⟨α, hα, rfl⟩
    rw [Real.norm_eq_abs, abs_eq (zero_le_one : (0 : ℝ) ≤ 1)] at hα
    rcases hα with rfl | rfl
    · simpa only [one_smul] using min_le_left ‖f - g‖ ‖f + g‖
    · simpa only [neg_one_smul, sub_neg_eq_add] using min_le_right ‖f - g‖ ‖f + g‖

/-- Real phase distances are attained without a continuity assumption. -/
instance (priority := 100) instIsPhaseDistanceAttainedReal : IsPhaseDistanceAttained ℝ E where
  exists_eq_norm_sub_smul f g := by
    by_cases h : ‖f - g‖ ≤ ‖f + g‖
    · refine ⟨1, norm_one, ?_⟩
      simpa only [one_smul, min_eq_left h] using phaseDistance_real_eq_min_aux f g
    · refine ⟨-1, by norm_num, ?_⟩
      simpa only [neg_one_smul, sub_neg_eq_add, min_eq_right (le_of_not_ge h)] using
        phaseDistance_real_eq_min_aux f g

/-- Real phase distance is the minimum of the norms of the difference and sum. -/
theorem phaseDistance_real_eq_min (f g : E) :
    min_{‖ω : ℝ‖ = 1} ‖f - ω • g‖ = min ‖f - g‖ ‖f + g‖ :=
  phaseDistance_real_eq_min_aux f g

end Real

section QuasiNorm

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiNorm E] [NormSMulClass 𝕜 E]

/-- Two vectors have zero phase distance exactly when they are phase equivalent. -/
@[simp] theorem phaseDistance_eq_zero_iff (f g : E) :
    inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = 0 ↔ PhaseEquivalent 𝕜 f g := by
  constructor
  · intro h
    let : TopologicalSpace E := IsQuasiSeminorm.topology E
    have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
    have hc : IsClosed ((fun α : 𝕜 ↦ α • g) '' Metric.sphere 0 1) :=
      ((isCompact_sphere (0 : 𝕜) 1).image
        (continuous_id.smul continuous_const)).isClosed
    suffices hf : f ∈ closure ((fun α : 𝕜 ↦ α • g) '' Metric.sphere 0 1) by
      obtain ⟨α, hα, hfg⟩ := hc.closure_eq ▸ hf
      exact ⟨α, by simpa only [Metric.mem_sphere, dist_zero_right] using hα, hfg.symm⟩
    refine (mem_closure_iff_nhds_basis (IsQuasiSeminorm.nhds_hasBasis f)).mpr ?_
    intro ε hε
    obtain ⟨d, ⟨α, hα, rfl⟩, hd⟩ := exists_lt_of_csInf_lt
      (show {d : ℝ | ∃ α : 𝕜, ‖α‖ = 1 ∧ d = ‖f - α • g‖}.Nonempty from
        ⟨‖f - g‖, 1, norm_one, by rw [one_smul]⟩) (h.symm ▸ hε)
    exact ⟨α • g, ⟨α, by simpa only [Metric.mem_sphere, dist_zero_right] using hα, rfl⟩,
      by simpa only [IsQuasiSeminorm.mem_ball, IsQuasiSeminorm.norm_sub_rev] using hd⟩
  · exact phaseDistance_eq_zero_of_phaseEquivalent

end QuasiNorm

section QuasiSeminormContinuity

variable [AddCommGroup E] [Module 𝕜 E] [Norm E] [IsQuasiSeminorm E]
variable [NormSMulClass 𝕜 E]

/-- Phase distance is jointly continuous when the homogeneous quasi-seminorm is continuous
in its induced topology. -/
theorem continuous_phaseDistance_of_continuous_norm
    (hnorm : @Continuous E ℝ (IsQuasiSeminorm.topology E) _ (fun x : E ↦ ‖x‖)) :
    let _ : TopologicalSpace E := IsQuasiSeminorm.topology E
    Continuous (fun p : E × E ↦ inf_{‖ω : 𝕜‖ = 1} ‖p.1 - ω • p.2‖) := by
  let : TopologicalSpace E := IsQuasiSeminorm.topology E
  have : IsTopologicalAddGroup E :=
    (IsQuasiSeminorm.addGroupFilterBasis E).isTopologicalAddGroup
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hc : Continuous (fun q : (E × E) × 𝕜 ↦ ‖q.1.1 - q.2 • q.1.2‖) :=
    hnorm.comp (continuous_fst.fst.sub (continuous_snd.smul continuous_fst.snd))
  simpa only [phaseDistance, Set.image, Metric.mem_sphere, dist_zero_right, eq_comm] using
    (isCompact_sphere (0 : 𝕜) 1).continuous_sInf hc

end QuasiSeminormContinuity

section Normed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Phase distances in normed spaces are always attained. -/
instance (priority := 100) instIsPhaseDistanceAttainedNormed : IsPhaseDistanceAttained 𝕜 E where
  exists_eq_norm_sub_smul f g :=
    exists_phaseDistance_eq_norm_sub_smul_of_lowerSemicontinuousOn f g
      ((continuous_const.sub (continuous_id.smul continuous_const)).norm.continuousOn
        |>.lowerSemicontinuousOn)

/-- Perturbing either vector changes phase distance by at most the corresponding norm
distances. -/
theorem phaseDistance_le_norm_sub_add_phaseDistance_add_norm_sub
    (f f' g g' : E) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ ‖f - f'‖ + (min_{‖ω : 𝕜‖ = 1} ‖f' - ω • g'‖) + ‖g - g'‖ := by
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

/-- In normed spaces, phase distance is jointly continuous in its two vector arguments. -/
theorem continuous_phaseDistance :
    Continuous (fun p : E × E ↦ min_{‖ω : 𝕜‖ = 1} ‖p.1 - ω • p.2‖) := by
  simpa +instances only [IsQuasiSeminorm.topology_eq] using
    continuous_phaseDistance_of_continuous_norm (𝕜 := 𝕜) (E := E)
      (by simpa +instances only [IsQuasiSeminorm.topology_eq] using
        (continuous_norm : Continuous (fun x : E ↦ ‖x‖)))

end Normed

section InnerProduct

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For orthogonal vectors `f`, `g`, every scalar `ω` of modulus one satisfies
`‖f - ω • g‖ = √(‖f‖ ^ 2 + ‖g‖ ^ 2)`. -/
theorem norm_sub_smul_eq_sqrt_of_inner_eq_zero {f g : H} (hfg : ⟪f, g⟫_𝕜 = 0)
    {ω : 𝕜} (hω : ‖ω‖ = 1) : ‖f - ω • g‖ = Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (f - ω • g))]
  simp only [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, hfg, mul_zero,
    map_zero, sub_zero, norm_smul, hω, one_mul]

/-- The phase distance between orthogonal vectors in a real or complex inner product space
is `√(‖f‖ ^ 2 + ‖g‖ ^ 2)`. -/
theorem phaseDistance_eq_sqrt_of_inner_eq_zero {f g : H} (hfg : ⟪f, g⟫_𝕜 = 0) :
    min_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ = Real.sqrt (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  apply IsLeast.csInf_eq
  exact ⟨⟨1, norm_one,
    (norm_sub_smul_eq_sqrt_of_inner_eq_zero hfg (ω := 1) norm_one).symm⟩,
    fun d ⟨ω, hω, hd⟩ ↦ (hd.trans (norm_sub_smul_eq_sqrt_of_inner_eq_zero hfg hω)).ge⟩

end InnerProduct

end PhaseRetrieval
