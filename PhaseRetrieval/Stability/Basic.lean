import PhaseRetrieval.Basic

/-!
# Stability of phase retrieval

Definitions for stability properties of phase retrieval.
-/

open scoped InnerProductSpace

namespace PhaseRetrieval

variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H]
variable [InnerProductSpace 𝕜 H]
variable {I : Type*}

/-- A family has the `σ`-strong complement property if, for every subset of indices, the
restriction to that subset or its complement is a frame with lower frame bound at least `σ`. -/
def has_sigma_strong_complement_property (σ : ℝ) (Φ : I → H) : Prop :=
  --0 < σ ∧
  ∀ (S : Set I),
    (is_frame (𝕜 := 𝕜) (fun n : S ↦ Φ n) ∧
      is_lower_frame_bound (𝕜 := 𝕜) σ (fun n : S ↦ Φ n)) ∨
    (is_frame (𝕜 := 𝕜) (fun n : (Sᶜ : Set I) ↦ Φ n) ∧
      is_lower_frame_bound (𝕜 := 𝕜) σ (fun n : (Sᶜ : Set I) ↦ Φ n))

end PhaseRetrieval
