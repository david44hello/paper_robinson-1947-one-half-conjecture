/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Core

/-!
# Three published theorems, as statements

The area theorem and the strong Grunsky inequality are proved in `Robinson/PlaneDegree/AreaAndGrunsky.lean`.
The proofs of Sections 4 to 7 use them. De Branges' theorem is not proved here. Only Lemma 4.4(ii) has it as a
hypothesis, and no other theorem of the library uses that lemma.
-/

@[expose] public section

namespace Robinson

open Complex

/-- The area theorem of Gronwall (Section 3), proved as `PlaneDegree.area_theorem`: if
`g(ζ) = ζ + b₀ + ∑_{n ≥ 1} b_n ζ^{-n}` is holomorphic and injective in `|ζ| > 1`, then the series
`∑_{n ≥ 1} n |b_n|²` converges and its sum is at most `1`.
Sources: T. H. Gronwall, Some remarks on conformal representation, Ann. of Math. 16 (1914/15), and
P. L. Duren, Univalent Functions, Springer 1983, Chapter 2. -/
def AreaTheorem : Prop :=
  ∀ (g : ℂ → ℂ) (b : ℕ → ℂ), DifferentiableOn ℂ g {ζ : ℂ | 1 < ‖ζ‖} →
    Set.InjOn g {ζ : ℂ | 1 < ‖ζ‖} →
    (∀ ζ : ℂ, 1 < ‖ζ‖ → HasSum (fun n : ℕ => b n * (ζ ^ n)⁻¹) (g ζ - ζ)) →
    Summable (fun n : ℕ => (n : ℝ) * ‖b n‖ ^ 2) ∧ ∑' n : ℕ, (n : ℝ) * ‖b n‖ ^ 2 ≤ 1

/-- The entries `√(nm) γ_{nm}` of the Grunsky matrix `C(g)` (Section 3). They are
`0` when `n = 0` or `m = 0`. -/
noncomputable def Cmat (γ : ℕ → ℕ → ℂ) (n m : ℕ) : ℂ := (Real.sqrt ((n : ℝ) * m) : ℂ) * γ n m

/-- The **strong Grunsky inequality** (Section 3), proved as `PlaneDegree.strong_grunsky_inequality`. Let
`G(ζ) = ζ + b₀ + b₁/ζ + ⋯` be holomorphic and injective in `|ζ| > 1`. Its Grunsky coefficients
`β_{nm}`, with the value `0` for `n = 0` or `m = 0`, are given by
`log ((G(ζ) - G(ω))/(ζ - ω)) = ∑ β_{nm} ζ⁻ⁿ ω⁻ᵐ`. Then for every `N` and all complex numbers
`x_n, y_m`, with all sums over `n, m < N`:
`|∑ x_n √(nm) β_{nm} y_m| ≤ (∑ |x_n|²)^{1/2} (∑ |y_m|²)^{1/2}`.
Sources: H. Grunsky, Koeffizientenbedingungen für schlicht abbildende meromorphe Funktionen, Math.
Z. 45 (1939), and C. Pommerenke, Univalent Functions, Vandenhoeck & Ruprecht 1975, Theorem 3.1. -/
def StrongGrunskyInequality : Prop :=
  ∀ (G : ℂ → ℂ) (b₀ : ℂ) (β : ℕ → ℕ → ℂ),
    DifferentiableOn ℂ G {ζ : ℂ | 1 < ‖ζ‖} → Set.InjOn G {ζ : ℂ | 1 < ‖ζ‖} →
    Filter.Tendsto (fun ζ : ℂ => G ζ - ζ) (Bornology.cobounded ℂ) (nhds b₀) →
    (∀ n m : ℕ, n = 0 ∨ m = 0 → β n m = 0) →
    (∀ ζ ω : ℂ, 1 < ‖ζ‖ → 1 < ‖ω‖ → ζ ≠ ω →
      Summable (fun nm : ℕ × ℕ => ‖β nm.1 nm.2 * ζ⁻¹ ^ nm.1 * ω⁻¹ ^ nm.2‖) ∧
        exp (∑' nm : ℕ × ℕ, β nm.1 nm.2 * ζ⁻¹ ^ nm.1 * ω⁻¹ ^ nm.2) = (G ζ - G ω) / (ζ - ω)) →
    ∀ (N : ℕ) (x y : ℕ → ℂ),
      ‖∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, x n * Cmat β n m * y m‖ ≤
        Real.sqrt (∑ n ∈ Finset.range N, ‖x n‖ ^ 2) * Real.sqrt (∑ m ∈ Finset.range N, ‖y m‖ ^ 2)

/-- De Branges' theorem, a published theorem that is not proved here and that only Lemma 4.4(ii) uses: the Taylor
coefficients of every `f ∈ 𝒮` satisfy `|a_n| ≤ n` for `n ≥ 2`.
Source: L. de Branges, A proof of the Bieberbach conjecture, Acta Math. 154 (1985). -/
def DeBrangesTheorem : Prop :=
  ∀ f : ℂ → ℂ, InS f → ∀ n : ℕ, 2 ≤ n → ‖coeff f n‖ ≤ (n : ℝ)

end Robinson
