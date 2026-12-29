/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Objects

/-!
# Two statements that the library proves

The power series of a holomorphic function on the bidisc is proved in `Proofs/BidiscSeries.lean`. The
Grunsky inequality for the class `𝒮` is proved in `Proofs/GrunskyExterior.lean`.
-/

@[expose] public section

namespace Robinson

open Complex Metric

/-- The power series of a holomorphic function on the bidisc (Section 3, for the Grunsky kernel): a function that is
continuous on `𝔻 × 𝔻` and holomorphic in each variable is the sum of a double power series `∑ c_{nm} sⁿ tᵐ` that
converges absolutely on all of `𝔻 × 𝔻`. It is proved in `Proofs/BidiscSeries.lean`. -/
def BidiscPowerSeries : Prop :=
  ∀ L : ℂ × ℂ → ℂ, ContinuousOn L (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) →
    (∀ t ∈ ball (0 : ℂ) 1, DifferentiableOn ℂ (fun s => L (s, t)) (ball (0 : ℂ) 1)) →
    (∀ s ∈ ball (0 : ℂ) 1, DifferentiableOn ℂ (fun t => L (s, t)) (ball (0 : ℂ) 1)) →
    ∃ c : ℕ → ℕ → ℂ, ∀ s t : ℂ, s ∈ ball (0 : ℂ) 1 → t ∈ ball (0 : ℂ) 1 →
      Summable (fun nm : ℕ × ℕ => ‖c nm.1 nm.2 * s ^ nm.1 * t ^ nm.2‖) ∧
        L (s, t) = ∑' nm : ℕ × ℕ, c nm.1 nm.2 * s ^ nm.1 * t ^ nm.2

/-- The strong Grunsky inequality for the class `𝒮` (Section 3): for `g ∈ 𝒮` with the Grunsky coefficients `γ_{nm}`, for
every `N` and all complex numbers `x_n, y_m`,
`|∑ x_n √(nm) γ_{nm} y_m| ≤ (∑ |x_n|²)^{1/2} (∑ |y_m|²)^{1/2}` with all sums over `n, m < N`. This says that the
Grunsky matrix `C(g)` has norm at most `1` on `ℓ²`. `Proofs/GrunskyExterior.lean` derives it from
`StrongGrunskyInequality`. -/
def GrunskyInequalityS : Prop :=
  ∀ (g : ℂ → ℂ) (γ : ℕ → ℕ → ℂ), InS g → IsGrunskyCoeff g γ →
    ∀ (N : ℕ) (x y : ℕ → ℂ),
      ‖∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, x n * Cmat γ n m * y m‖ ≤
        Real.sqrt (∑ n ∈ Finset.range N, ‖x n‖ ^ 2) * Real.sqrt (∑ m ∈ Finset.range N, ‖y m‖ ^ 2)

end Robinson
