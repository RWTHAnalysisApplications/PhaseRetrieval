import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Bases
import Mathlib.Data.Complex.Basic

/-!
# Basic definitions for phase retrieval

Definitions of frames, phase equivalence, phase retrieval, and the complement property in
real or complex Hilbert spaces.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}


/-- `A` is a lower frame bound for a family of vectors. -/
def IsLowerFrameBound (A : ℝ) (Φ : I → H) : Prop :=
  ∀ f : H,
    A * ‖f‖ ^ 2 ≤ ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2

-- Note: We explicitly need to state the summability of the frame coefficients
--       in the definition of an upper frame bound, because Lean doesnt automatically
--       infer it from the inequality.
/-- `B` is an upper frame bound for a family of vectors. -/
def IsUpperFrameBound (B : ℝ) (Φ : I → H) : Prop :=
  (∀ f : H, Summable (fun n : I ↦ ‖⟪f, Φ n⟫_𝕜‖ ^ 2)) ∧
  ∀ f : H,
    ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2

/-- The squared frame coefficients are summable when an upper frame bound exists. -/
theorem IsUpperFrameBound.summable {B : ℝ} {Φ : I → H}
    (hΦ : IsUpperFrameBound (𝕜 := 𝕜) B Φ) (f : H) :
    Summable (fun n : I ↦ ‖⟪f, Φ n⟫_𝕜‖ ^ 2) :=
  hΦ.1 f

/-- The frame-coefficient sum satisfies its specified upper frame bound. -/
theorem IsUpperFrameBound.le {B : ℝ} {Φ : I → H}
    (hΦ : IsUpperFrameBound (𝕜 := 𝕜) B Φ) (f : H) :
    ∑' n : I, ‖⟪f, Φ n⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2 :=
  hΦ.2 f

/-- The analysis operator of a family with an upper frame bound, taking values in `ℓ²`. -/
def analysisOperator (Φ : I → H) {B : ℝ}
    (hΦ : IsUpperFrameBound (𝕜 := 𝕜) B Φ) : H → lp (fun _ : I ↦ 𝕜) 2 :=
  fun f ↦ ⟨fun n ↦ ⟪f, Φ n⟫_𝕜, by
    apply memℓp_gen
    simpa using hΦ.summable f⟩

/-- The magnitude analysis operator of a family with an upper frame bound, taking values in
`ℓ²`. -/
def magnitudeAnalysisOperator (Φ : I → H) {B : ℝ}
    (hΦ : IsUpperFrameBound (𝕜 := 𝕜) B Φ) : H → lp (fun _ : I ↦ ℝ) 2 :=
  fun f ↦ ⟨fun n ↦ ‖⟪f, Φ n⟫_𝕜‖, by
    apply memℓp_gen
    simpa using hΦ.summable f⟩

/-- The squared distance between two magnitude-analysis vectors is the sum of the
squared differences of their magnitude measurements. -/
theorem norm_magnitudeAnalysisOperator_sub_sq_eq_tsum
    (Φ : I → H) {B : ℝ}
    (hΦ : IsUpperFrameBound (𝕜 := 𝕜) B Φ) (f g : H) :
    ‖magnitudeAnalysisOperator Φ hΦ f -
        magnitudeAnalysisOperator Φ hΦ g‖ ^ 2 =
      ∑' n : I, (‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖) ^ 2 := by
  let x := magnitudeAnalysisOperator Φ hΦ f - magnitudeAnalysisOperator Φ hΦ g
  have hp : 0 < ENNReal.toReal 2 := by norm_num
  calc
    ‖magnitudeAnalysisOperator Φ hΦ f - magnitudeAnalysisOperator Φ hΦ g‖ ^ 2 =
        ∑' n : I, ‖x n‖ ^ 2 := by
          simpa [x] using lp.norm_rpow_eq_tsum hp x
    _ = _ := tsum_congr fun n ↦ by
      change ‖‖⟪f, Φ n⟫_𝕜‖ - ‖⟪g, Φ n⟫_𝕜‖‖ ^ 2 = _
      simp [Real.norm_eq_abs, sq_abs]

/-- A family of vectors satisfies the frame inequalities with bounds `A` and `B`. -/
def IsFrameWithBounds (A B : ℝ) (Φ : I → H) : Prop :=
  0 < A ∧ A ≤ B ∧
  IsLowerFrameBound (𝕜 := 𝕜) A Φ ∧
  IsUpperFrameBound (𝕜 := 𝕜) B Φ

/-- A family with specified frame bounds has the specified upper frame bound. -/
theorem IsFrameWithBounds.upperFrameBound {A B : ℝ} {Φ : I → H}
    (hΦ : IsFrameWithBounds (𝕜 := 𝕜) A B Φ) :
    IsUpperFrameBound (𝕜 := 𝕜) B Φ :=
  hΦ.2.2.2

/-- A family of vectors is a frame if it admits positive lower and upper frame bounds. -/
def IsFrame (Φ : I → H) : Prop :=
  ∃ A B : ℝ, IsFrameWithBounds (𝕜 := 𝕜) A B Φ

/-- Two vectors are phase equivalent if one is a unimodular scalar multiple of the other. -/
def PhaseEquivalent (f g : H) : Prop :=
  ∃ (α : 𝕜), (‖α‖ = 1) ∧ (f = α • g)

/-- A family does phase retrieval if its magnitude measurements determine vectors up to phase. -/
def DoesPhaseRetrieval (Φ : I → H) : Prop :=
  ∀ (f g : H),
    ((∀ n : I,
      ‖⟪f, (Φ n)⟫_𝕜‖ = ‖⟪g, (Φ n)⟫_𝕜‖) →
      PhaseEquivalent (𝕜 := 𝕜) f g)

/-- The phase distance between two vectors is the infimum of the distances from one to
any phase equivalent vector. -/
noncomputable def phaseDistance (f g : H) : ℝ :=
  sInf {d : ℝ | ∃ α : 𝕜, ‖α‖ = 1 ∧ d = ‖f - α • g‖}

/-- A family has the complement property if every subset or its complement densely spans the
space. -/
def HasComplementProperty (Φ : I → H) : Prop :=
  ∀ (S : Set I),
    Submodule.topologicalClosure (Submodule.span 𝕜 (Φ '' S)) = ⊤ ∨
    Submodule.topologicalClosure (Submodule.span 𝕜 (Φ '' (Sᶜ))) = ⊤

end PhaseRetrieval
