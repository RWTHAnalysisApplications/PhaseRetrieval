# PhaseRetrieval

PhaseRetrieval is a [Lean 4](https://lean-lang.org/) library formalizing the mathematics of
phase retrieval, built on [Mathlib](https://github.com/leanprover-community/mathlib4) and on the
Banach lattice library [BanLat](https://github.com/davidmunozlahoz/banlat).

Phase retrieval asks when a signal `f` is determined, up to a global phase factor, by
measurements that have lost their phase, such as the magnitudes `|⟪f, φₙ⟫|` of its frame
coefficients, the modulus `|f|` of a function in a function space, or samples of the spectrogram
`|V_g f|`. Stable phase retrieval asks in addition whether this recovery is Lipschitz or Hölder
continuous.

Every statement in the library is checked by Lean. The library contains no custom
axioms.

## What is formalized

The library has three settings, each with
its own namespace and its own predicates `does_PR`, `does_lipschitz_SPR` and `does_holder_SPR`:

| Setting | Measurement | Namespace |
|---|---|---|
| Families of vectors in an inner product space | `‖⟪f, Φ n⟫‖` | `PhaseRetrieval.InnerProductMeasurements` |
| Real vector lattices | `\|f\|` | `PhaseRetrieval.VectorLattices.Real` |
| Complex vector lattices | `\|f\|_ℂ` | `PhaseRetrieval.VectorLattices.Complex` |

The abstract framework and the supporting analysis are in the namespace `PhaseRetrieval`.

### Abstract framework

[`Retrieval/Core`](PhaseRetrieval/Retrieval/Core) defines phase retrieval and its stability for an
arbitrary measurement map `M : E → R` between real or complex quasi-seminormed spaces:

- `is_phase_retrievable M`: if `M f = M g`, then `f = ω • g` for some scalar with `‖ω‖ = 1`.
- `phaseDistance f g`, written `inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖`.
- `has_lipschitz_SPR M C`: `inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖`.
- `has_holder_SPR M C γ`:
  `inf_{‖ω : 𝕜‖ = 1} ‖f - ω • g‖ ≤ C * ‖M f - M g‖ ^ γ * (‖f‖ + ‖g‖) ^ (1 - γ)`.

The three settings are instances of this framework, so general facts (stability implies
uniqueness, passage to closures, transfer along linear maps) are proved once.

Two reductions are proved for measurements that ignore global phases, `M (ω • f) = M f` for
`‖ω‖ = 1`, and whose discrepancy `‖M f - M g‖` does not increase when the pair `(f, g)` is
replaced by `(f - r • (f + g), g - r • (f + g))` with `0 ≤ r ≤ 1 / 2`. The magnitude measurements
of a family of vectors and the modulus in a vector lattice with a solid norm are of this kind.

| Result | Lean name |
|---|---|
| Orthogonal reduction: on a subspace of an inner product space, `C`-Lipschitz stability holds as soon as it holds for orthogonal pairs | `has_lipschitz_SPR_on_iff_orthogonal` |
| On a subspace of a normed space, it is enough to test pairs with phase distance at least `(1 / √2) * √(‖u‖² + ‖v‖²)`; the constant is kept over `ℝ` and multiplied by `√2` over `ℂ` | `has_lipschitz_SPR_on_of_almost_orthogonal_normed_real`, `has_lipschitz_SPR_on_of_almost_orthogonal_normed_complex` |
| On a subspace of a normed space, `(C, γ)`-Hölder stability implies Lipschitz stability with constant `√2 * C ^ (1 / γ) * 2 ^ ((1 - γ) / γ)` | `has_lipschitz_SPR_on_of_has_holder_SPR_on_normed` |
| On a subspace of a real quasi-normed space, Hölder stability with a fixed exponent is equivalent to Lipschitz stability | `exists_has_holder_SPR_on_iff_exists_has_lipschitz_SPR_on_quasiNormed_real` |
| Every two-dimensional real or complex normed space is isomorphic to Euclidean space with distortion at most `√2` | `exists_euclidean_equiv_with_pointwise_norm_bounds` |

Phase retrieval is itself an instance of a more general notion: `is_retrievable r M` says that
`M x = M y` implies `x ≈ y` for an arbitrary equivalence relation `r : Setoid X`, and
`is_phase_retrievable` is the case `r = phaseSetoid 𝕜 X`. The library proves nothing at this
generality yet; it is there so that other ambiguities can be added without a new definition.

### Frames and magnitude measurements

A family `Φ : I → H` in a real or complex inner product space *does phase retrieval* (`does_PR Φ`)
if the magnitudes `‖⟪f, Φ n⟫‖` determine `f` up to a global phase.

| Result | Lean name |
|---|---|
| A family doing phase retrieval has the complement property; over `ℝ` the two are equivalent | `has_complement_property_of_does_PR`, `does_PR_iff_has_complement_property` |
| In dimension `d`, a finite family doing phase retrieval has at least `2 d - 1` vectors | `two_mul_finrank_sub_one_le_card_of_does_PR` |
| Over `ℝ`, full-spark families with at least `2 d - 1` vectors do phase retrieval, and such families contain an open dense set of frames doing phase retrieval | `does_PR_of_is_full_spark`, `exists_isOpen_dense_is_frame_and_does_PR` |
| Four vectors in `ℂ²` do phase retrieval under a non-collinearity condition | `does_PR_of_not_collinear` |
| Over `ℝ`, the `σ`-strong complement property gives Lipschitz stability with constant `(√σ)⁻¹` | `does_lipschitz_SPR_with_of_has_sigma_strong_complement_property` |
| `C`-Lipschitz stability can be tested on orthogonal pairs `f`, `g`, whose phase distance is `√(‖f‖² + ‖g‖²)` | `does_lipschitz_SPR_with_iff_orthogonal` |
| Hölder-stable phase retrieval is equivalent to Lipschitz-stable phase retrieval, on the whole space and on every subspace | `does_holder_SPR_iff_does_lipschitz_SPR`, `does_holder_SPR_on_iff_does_lipschitz_SPR_on` |
| In an infinite-dimensional Hilbert space, no family of vectors does Hölder-stable phase retrieval, and in particular none does Lipschitz-stable phase retrieval | `not_does_holder_SPR_of_not_finiteDimensional`, `not_does_lipschitz_SPR_of_not_finiteDimensional` |
| Hölder stability holds on vectors that are approximated sufficiently fast by finite-dimensional subspaces | `holder_stability_on_approximable_vectors` |

### Vector lattices

A subset of a real or complex vector lattice does phase retrieval if the lattice modulus `|f|`
determines `f` up to a global phase.

| Result | Lean name |
|---|---|
| A real subspace does phase retrieval iff it contains no pair of nonzero disjoint vectors | `does_PR_iff_abs_inf_abs_ne_zero` |
| A real subspace does `C`-Lipschitz stable phase retrieval iff `1 / C ≤ ‖\|u\| ⊓ \|v\|‖` for all unit vectors `u`, `v` in it | `does_lipschitz_SPR_with_iff_uniform_inf_abs_bound` |
| On a subspace of a real normed vector lattice, `C`-Lipschitz stability can be tested on pairs with phase distance at least `(1 / √2) * √(‖f‖² + ‖g‖²)`, and in `L²(μ)` on orthogonal pairs | `Real.does_lipschitz_SPR_with_iff_almost_orthogonal`, `Real.does_lipschitz_SPR_with_iff_orthogonal` |
| On a subspace of a real quasi-normed vector lattice, Hölder stability is equivalent to Lipschitz stability | `Real.does_holder_SPR_iff_does_lipschitz_SPR` |
| For `1 ≤ p < ∞`, no infinite-dimensional subspace of real or complex `ℓᵖ(ℕ)` does Lipschitz-stable phase retrieval for the coordinatewise modulus | `Real.not_does_lipschitz_SPR_ellp_of_not_finiteDimensional`, `Ellp.not_exists_has_lipschitz_SPR_on_toNorm_of_not_finiteDimensional` |
| A complex subspace doing phase retrieval contains no pair of nonzero disjoint vectors | `modulus_inf_modulus_ne_zero_of_does_PR` |
| A complex subspace closed under conjugation does phase retrieval iff its dimension is at most one | `does_PR_iff_rank_le_one_of_star_mem` |
| On a subspace of a uniformly complete complex normed vector lattice whose norm is solid on the self-adjoint part, Hölder stability is equivalent to Lipschitz stability | `Complex.does_holder_SPR_iff_does_lipschitz_SPR` |
| Over `ℝ`, a family `Φ` does phase retrieval iff the range of its analysis operator does phase retrieval in `ℓ²`; stability transfers with constants rescaled by the frame bounds | `does_PR_iff_does_PR_range_analysisOperator`, `does_lipschitz_SPR_with_of_range_analysisOperator` |

Names written with a prefix `Real.`, `Complex.` or `Ellp.` live in the corresponding
sub-namespace of `PhaseRetrieval.VectorLattices`; the same short name can occur in several of them.

### Time-frequency analysis

| Result | Lean name |
|---|---|
| Orthogonality relations for the short-time Fourier transform (STFT): `⟪V_{g₁} f₁, V_{g₂} f₂⟫ = ⟪f₁, f₂⟫ * conj ⟪g₁, g₂⟫` | `inner_stftCLM` |
| `‖V_g f‖₂ = ‖f‖₂ ‖g‖₂`, and the STFT with a nonzero window is injective | `norm_stftCLM`, `stft_injective` |
| The cross-ambiguity function `A (f, g) (x, ω) = ∫ f (t + x / 2) * conj (g (t - x / 2)) * exp (-2πi ⟪t, ω⟫) dt` is the STFT up to a phase: `A (f, g) (x, ω) = exp (πi ⟪x, ω⟫) * V_g f (x, ω)` | `crossAmbiguityFunction_eq_smul_stft` |
| The Fourier transform of `V_{g₁} f₁ * conj (V_{g₂} f₂)` at `(ω, -x)` is `A (f₁, f₂) (x, ω) * conj (A (g₁, g₂) (x, ω))`; in particular the Fourier transform of the spectrogram `\|V_g f\|²` is `A f * conj (A g)` (ambiguity function relation) | `integral_fourierChar_smul_stft_mul_conj_stft`, `integral_fourierChar_smul_norm_stft_sq` |
| The ambiguity function `A f = A (f, f)` determines `f ∈ L²` up to a global phase | `ambiguityFunction_eq_iff_exists_smul` |
| The Bargmann transform is an isometry from `L²(ℝ)` into the Fock space `F²_π` | `eLpNorm_bargmann`, `bargmann_mem_fockSpace` |
| The Bargmann transform is the STFT with Gaussian window, up to an explicit factor | `bargmann_eq_stft_hermite₀` |
| A set of lower density greater than `α / π` is a set of uniqueness for `F²_α` | `is_uniqueness_set_fockSpace_of_lt_lowerDensity` |
| A shifted lattice of covolume at most `π / α` is a set of uniqueness for `F²_α` | `is_uniqueness_set_fockSpace_vadd_zlattice` |
| A lattice has lower density `1 / covolume` | `lowerDensity_zlattice` |

### Phase retrieval from sampled spectrograms

Sampling `|V_g f|` on a set `S` of the time-frequency plane is phase retrieval with the Gabor
system `gaborSystem g S`; with several windows it is `multiGaborSystem g S`.

| Result | Lean name |
|---|---|
| With a single window, samples on a shifted lattice never determine all signals in `L²(ℝ)` up to a global phase | `not_does_PR_gaborSystem_lattice` |
| The four windows `h₀` and `βₖ h₀ + h₁`, with `β₁, β₂, β₃` not collinear, do phase retrieval on every shifted lattice of covolume at most `1 / 2` | `does_PR_multiGaborSystem_zlattice_of_not_collinear` |
| The same holds on every sampling set of lower density greater than `2` | `does_PR_multiGaborSystem_hermiteCombination_of_lt_lowerDensity` |
| For real-valued signals, the shifted rectangular lattice `(0, b / 4) + aℤ × bℤ` suffices whenever `a b ≤ 1` | `does_PR_on_multiGaborSystem_shifted_rectangular_of_not_collinear` |

Here `h₀ t = 2^{1/4} exp (-π t²)` and `h₁ t = 2π t h₀ t`.

## Repository layout

```
PhaseRetrieval/
├── Retrieval/
│   ├── Core/                       abstract phase retrieval, phase distance, stability,
│   │                               orthogonal reduction, Hölder implies Lipschitz
│   ├── InnerProductMeasurements/   families of vectors: complement property, full spark,
│   │                               stability, sampled STFT
│   └── VectorLattices/             real and complex vector lattices
├── FrameTheory/                    frame bounds, frames, analysis operator
├── TimeFrequency/                  time-frequency shifts, STFT, ambiguity function, Hermite
│                                   windows, Bargmann transform
├── Analysis/                       Fock spaces, polyanalytic functions, sets of uniqueness,
│                                   modified Weierstrass σ-function, Wronskian, Euclidean
│                                   renorming of two-dimensional spaces
├── LinearAlgebra/, MeasureTheory/, Geometry/
│                                   lattices in the plane, lower density, trilateration
└── Examples/                       four-window STFT theorems, failure of stability in `ℓᵖ`
```

[`PhaseRetrieval.lean`](PhaseRetrieval.lean) imports every module.

## Using the library

The Lean toolchain and the Mathlib and BanLat revisions are pinned by the repository. To build:

```bash
git clone https://github.com/steffencarstensen/PhaseRetrieval.git
cd PhaseRetrieval
lake exe cache get
lake build
```

To use the library in another project, add it to your `lakefile.toml` and make sure your project
uses the same Lean toolchain:

```toml
[[require]]
name = "PhaseRetrieval"
git = "https://github.com/steffencarstensen/PhaseRetrieval"
rev = "main"
```

API documentation can be generated locally with
[doc-gen4](https://github.com/leanprover/doc-gen4):

```bash
cd docbuild
lake build PhaseRetrieval:docs
```

This writes a static website to `docbuild/.lake/build/doc`. Its search and navigation do not work
when `index.html` is opened directly as a file, so serve the folder locally,

```bash
python3 -m http.server 8000 --directory .lake/build/doc
```

and open <http://localhost:8000> in a browser.

## Conventions

The library follows the Mathlib naming and style conventions, with the deviations recorded in
[STYLE.md](STYLE.md). Two of them are visible in every statement:

- Predicates are written in `snake_case` (`does_PR`, `is_frame`, `has_lipschitz_SPR`), and
  "phase retrieval" and "stable phase retrieval" are abbreviated `PR` and `SPR` in names.
- The scalar field is an implicit argument that Lean cannot infer, so statements specify it as
  `does_PR (𝕜 := ℂ) Φ`.

## How the library was developed

Development is human-directed and LLM-assisted. The authors chose the results, definitions and
theorem statements and reviewed every signature; the proofs were written by LLM coding agents
(OpenAI Codex and Claude Code) and checked by Lean. The files [AGENTS.md](AGENTS.md) and
[STYLE.md](STYLE.md) contain the instructions given to the agents. They and the workflow are
adapted from BanLat; an introduction to this way of working is given
[here](https://davidmunozlahoz.github.io/aymath/The-LLM/#the-llm).

## References

Lean files in this repository do not cite the literature, so the sources of the formalized
results are collected here.

- R. Balan, P. Casazza, D. Edidin, *On signal reconstruction without phase*,
  Appl. Comput. Harmon. Anal. 20 (2006), 345–356.
- A. S. Bandeira, J. Cahill, D. G. Mixon, A. A. Nelson, *Saving phase: injectivity and stability
  for phase retrieval*, Appl. Comput. Harmon. Anal. 37 (2014), 106–125.
- P. G. Casazza, D. Ghoreishi, S. Jose, J. C. Tremain, *Norm retrieval and phase retrieval by
  projections*. [arXiv:1701.08014](https://arxiv.org/abs/1701.08014)
- J. Cahill, P. G. Casazza, I. Daubechies, *Phase retrieval in infinite-dimensional Hilbert
  spaces*, Trans. Amer. Math. Soc. Ser. B 3 (2016), 63–76.
  [arXiv:1601.06411](https://arxiv.org/abs/1601.06411)
- D. Freeman, T. Oikhberg, B. Pineau, M. A. Taylor, *Stable phase retrieval in function spaces*,
  Math. Ann. (2024). [arXiv:2210.05114](https://arxiv.org/abs/2210.05114)
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001.
- P. Grohs, S. Koppensteiner, M. Rathmair, *Phase retrieval: uniqueness and stability*,
  SIAM Rev. 62 (2020), no. 2, 301–350. [arXiv:1901.07911](https://arxiv.org/abs/1901.07911)
- P. Grohs, L. Liehr, *On foundational discretization barriers in STFT phase retrieval*,
  J. Fourier Anal. Appl. 28 (2022), no. 39. [arXiv:2111.02227](https://arxiv.org/abs/2111.02227)
- P. Grohs, L. Liehr, M. Rathmair, *Multi-window STFT phase retrieval: lattice uniqueness*,
  J. Funct. Anal. 288 (2025), no. 110733. [arXiv:2207.10620](https://arxiv.org/abs/2207.10620)
- A. M. Perelomov, *On the completeness of a system of coherent states*,
  Theoret. and Math. Phys. 6 (1971), 156–164.

## Authors and license

PhaseRetrieval is developed by Steffen Carstensen and Jesús Illescas-Fiorito. It is released
under the [Apache 2.0 license](LICENSE). Citation metadata is in [CITATION.cff](CITATION.cff).
