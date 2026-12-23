/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Objects

/-!
# Further definitions for the Grunsky matrix

The function `p = z f'/f`, the vectors `α(z)` and `β(z)`, and the numbers `σ₊`, `σ₋`, `d`, `φ` of
Section 6. A sequence is a function on `ℕ`, with the value `0` at the indices that the paper does not
use.
-/

@[expose] public section

namespace Robinson

open Complex Metric

/-- `p(z) = z f'(z)/f(z)`, with its value `1` at `z = 0` (Section 3). -/
noncomputable def pfun (f : ℂ → ℂ) (z : ℂ) : ℂ := if z = 0 then 1 else z * deriv f z / f z

/-- `α(z) = (zⁿ/√n)_{n ≥ 1}` (Section 3). -/
noncomputable def alphaV (z : ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else z ^ n / (Real.sqrt n : ℂ)

/-- `β(z) = (√n zⁿ)_{n ≥ 1}` (Section 6). -/
noncomputable def betaV (z : ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else (Real.sqrt n : ℂ) * z ^ n

/-- The four real vectors `u_e, v_e, β₀, β₁` with `a_e(s) = u_e + i v_e` and `b_e(s) = β₀ + i β₁` at
`s = 2^{-1/2} e^{iθ/4}` (Section 7). -/
noncomputable def wEven (θ : ℝ) (j : Fin 4) (n : ℕ) : ℝ :=
  ![(aEven (sθ θ) n).re, (aEven (sθ θ) n).im, (bEven (sθ θ) n).re, (bEven (sθ θ) n).im] j

/-- `σ₊ = (A_o + |Z_o|)/2` (Section 6). -/
noncomputable def sigP (θ : ℝ) : ℝ := (Ao + ‖Zo θ‖) / 2

/-- `σ₋ = (A_o - |Z_o|)/2` (Section 6). -/
noncomputable def sigM (θ : ℝ) : ℝ := (Ao - ‖Zo θ‖) / 2

/-- `d = 4√(σ₊σ₋)` (Section 6). -/
noncomputable def dFar (θ : ℝ) : ℝ := 4 * Real.sqrt (sigP θ * sigM θ)

/-- `φ = arg Z_o` (Section 6). -/
noncomputable def phiFar (θ : ℝ) : ℝ := Complex.arg (Zo θ)

end Robinson
