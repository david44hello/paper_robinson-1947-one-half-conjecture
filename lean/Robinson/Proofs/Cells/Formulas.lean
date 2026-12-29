/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.CellNumbers

/-!
# Lemma 4.8: closed forms

The functions of Lemma 4.8 at the two points `±17/80`, their derivatives, and bounds that need only
rational numbers. Every definition makes sense in any field, so the same formula is used for real
numbers and for the exact test in `ℚ`.
-/

@[expose] public section

namespace Robinson.Cells

variable {K : Type*} [Field K]

/-- The number `y₀ = 17/80`. -/
def yv : K := 17 / 80

/-- `N₊(x) = x (1 + ⅔ x)`. -/
def nP (x : K) : K := x * (1 + 2 / 3 * x)

/-- `B₁(x)`. -/
def b1 (x : K) : K := 16 / 15 * (x ^ 2 / (1 - 2 * x))

/-- The derivative of `B₁`. -/
def b1d (x : K) : K := 16 / 15 * (2 * x * (1 - x) / (1 - 2 * x) ^ 2)

/-- `B₂(x)`. -/
def b2 (x : K) : K :=
  256 / 243 * (x ^ 4 / (1 - 2 / 3 * x) ^ 2) +
    4096 / 3645 * (x ^ 5 / ((1 - 2 / 3 * x) ^ 2 * (1 - 2 * x)))

/-- The derivative of `B₂`. -/
def b2d (x : K) : K :=
  256 / 243 * (4 * x ^ 3 / (1 - 2 / 3 * x) ^ 2 + 4 / 3 * x ^ 4 / (1 - 2 / 3 * x) ^ 3) +
    4096 / 3645 * (5 * x ^ 4 / ((1 - 2 / 3 * x) ^ 2 * (1 - 2 * x)) +
      4 / 3 * x ^ 5 / ((1 - 2 / 3 * x) ^ 3 * (1 - 2 * x)) +
      2 * x ^ 5 / ((1 - 2 / 3 * x) ^ 2 * (1 - 2 * x) ^ 2))

/-- The product `N₊ B₂`. -/
def gg (x : K) : K := nP x * b2 x

/-- The derivative of `N₊ B₂`. -/
def ggd (x : K) : K := (1 + 4 / 3 * x) * b2 x + nP x * b2d x

/-- `Z₆(x)` with `ν⁺ = ν`. -/
def z6 (ν x : K) : K :=
  20 / 33 * (4 / 3) ^ 6 * (x ^ 7 / ((1 - 2 / 3 * x) ^ 3 * (1 - 2 * x) * (1 - ν * x) ^ 3))

/-- The derivative of `Z₆`. -/
def z6d (ν x : K) : K :=
  20 / 33 * (4 / 3) ^ 6 *
    (7 * x ^ 6 / ((1 - 2 / 3 * x) ^ 3 * (1 - 2 * x) * (1 - ν * x) ^ 3) +
      2 * x ^ 7 / ((1 - 2 / 3 * x) ^ 4 * (1 - 2 * x) * (1 - ν * x) ^ 3) +
      2 * x ^ 7 / ((1 - 2 / 3 * x) ^ 3 * (1 - 2 * x) ^ 2 * (1 - ν * x) ^ 3) +
      3 * ν * x ^ 7 / ((1 - 2 / 3 * x) ^ 3 * (1 - 2 * x) * (1 - ν * x) ^ 4))

/-- The bracket of `Z₁`, with `a = 1 - ν⁺x` and `w = 𝒴(x)`. -/
def k1 (a w : K) : K := 1 / (a ^ 2 * w) + 1 / (a * w ^ 2)

/-- The bracket of `Z₂`, with `a = 1 - ν⁺x` and `w = 𝒴(x)`. -/
def k2 (a w : K) : K := 2 / (a ^ 3 * w) + 1 / (a ^ 2 * w ^ 2)

/-- The derivative of the bracket of `Z₂`, with `a = 1 - ν⁺x`, `w = 𝒴(x)` and `d = -𝒴'(x)`. -/
def k2d (ν a w d : K) : K :=
  6 * ν / (a ^ 4 * w) + 2 * (d + ν) / (a ^ 3 * w ^ 2) + 2 * d / (a ^ 2 * w ^ 3)

/-- The value of `𝒴(x)` with `√η⁺ = s`. -/
def ww (ν s x : K) : K := 1 - ν * x - s * b1 x

/-- `Z₂(x)` with `√η⁺ = s`. -/
def z2 (ν s x : K) : K := gg x * k2 (1 - ν * x) (ww ν s x)

/-- The derivative of `Z₂` with `√η⁺ = s`. -/
def z2d (ν s x : K) : K :=
  ggd x * k2 (1 - ν * x) (ww ν s x) + gg x * k2d ν (1 - ν * x) (ww ν s x) (ν + s * b1d x)

/-- `𝔥[Z]` from the values `p = Z(y₀)` and `m = Z(-y₀)`. -/
def hC (p m : K) : K := (p - m) / (2 * yv)

/-- `𝔴[Z]` from the values `p`, `m` of `Z` and `dp`, `dm` of its derivative at `±y₀`. -/
def wC (p m dp dm : K) : K :=
  (yv * (dp + dm) / 2 + 7 / 3 * ((p - m) / 2)) / yv ^ 3 + (dp - dm) / (4 * yv ^ 3)

/-- `v = (ν⁺)⁴ + (4/3)(ν⁺)³`. -/
def vV (ν : K) : K := ν ^ 4 + 4 / 3 * ν ^ 3

/-- `T⁺`. -/
def tT (ν : K) : K :=
  (2 * ν ^ 3 + 20 / 3 * ν ^ 2 + 32 / 9 * ν + 16 / 3 * vV ν * yv ^ 2) /
    (1 - 4 / 3 * ν * yv ^ 2 - vV ν * yv ^ 4)

/-- An upper bound of `𝔥[Z₁]`, if `√η⁺ ≤ s`. -/
def h1U (ν s : K) : K :=
  (nP yv * b1 yv * k1 (1 - ν * yv) (ww ν s yv) -
    nP (-yv) * b1 (-yv) * k1 (1 + ν * yv) (ww ν s (-yv))) / (2 * yv)

/-- An upper bound of `Z₂(y₀)`, if `√η⁺ ≤ s`. -/
def pU (ν s : K) : K := gg yv * k2 (1 - ν * yv) (ww ν s yv)

/-- An upper bound of `-Z₂(-y₀)`, if `√η⁺ ≤ s`. -/
def mU (ν s : K) : K := -gg (-yv) * k2 (1 + ν * yv) (ww ν s (-yv))

/-- An upper bound of `𝔥[Z₂]`, if `√η⁺ ≤ s`. -/
def h2U (ν s : K) : K := (pU ν s + mU ν s) / (2 * yv)

/-- An upper bound of `Z₂'(y₀)`, if `√η⁺ ≤ s`. -/
def dpU (ν s : K) : K :=
  ggd yv * k2 (1 - ν * yv) (ww ν s yv) +
    gg yv * k2d ν (1 - ν * yv) (ww ν s yv) (ν + s * b1d yv)

/-- An upper bound of `-Z₂'(-y₀)`, if `r ≤ √η⁺ ≤ s`. -/
def dmU (ν r s : K) : K :=
  -ggd (-yv) * k2 (1 + ν * yv) (ww ν r (-yv)) -
    gg (-yv) * k2d ν (1 + ν * yv) (ww ν s (-yv)) (ν + r * b1d (-yv))

/-- An upper bound of `𝔴[Z₂]`, if `r ≤ √η⁺ ≤ s`. -/
def w2U (ν r s : K) : K :=
  ((yv / 2 + 1 / 4) * dpU ν s + (1 / 4 - yv / 2) * dmU ν r s + 7 / 6 * (pU ν s + mU ν s)) / yv ^ 3

variable [LinearOrder K]

/-- `Π̂₋`. -/
def pH (ν : K) : K :=
  (1 - min (20 / 9) (ν ^ 2 + 4 / 3 * ν) * yv ^ 2) / (1 + ν ^ 2 * yv ^ 2) ^ 2

/-- `N₆`. -/
def n6 (ν : K) : K :=
  (wC (z6 ν yv) (z6 ν (-yv)) (z6d ν yv) (z6d ν (-yv)) + tT ν * hC (z6 ν yv) (z6 ν (-yv))) / pH ν

/-- A lower bound of `Π₋`, if `√η⁺ ≤ s`. -/
def piL (ν s : K) : K := pH ν - s * h1U ν s

/-- The numerator of the upper bound of `Λ`, if `r ≤ √η⁺ ≤ s` and `n⁺ ≤ n`. -/
def numU (ν r s n : K) : K := w2U ν r s + tT ν * h2U ν s + n * h1U ν s

/-- A lower bound of `δ` on the cell `[lo, hi]`. -/
def dL (lo hi ν r s n : K) : K :=
  1 / yv ^ 2 * (22 / 25 + 21 / 100 * lo) - hi * (numU ν r s n / piL ν s)

/-- `ν⁺` as a function of `ρ₋`. -/
def nuC (lo : K) : K := max (20 / 29) (2 - 8 / 3 * lo)

/-- `η⁺` as a function of the ends of the cell. -/
def etaC (lo hi : K) : K := min 1 (4 * max (lo * (1 - lo)) (hi * (1 - hi)))

/-- The leading coefficient of the quadratic polynomial in `ϰ`, with the lower bound `d` of `δ`. -/
def qA (hi d : K) : K := d ^ 2 - 130 * hi

/-- The middle coefficient of the quadratic polynomial in `ϰ`, with the lower bound `d` of `δ`. -/
def qB (hi ν d : K) : K := 2 * (293 / 540) * d - hi * (20 + n6 ν ^ 2)

/-- The inequalities between rational numbers that prove Lemma 4.8 on one cell `[lo, hi]`. Here
`ν = ν⁺`, `η = η⁺`, the interval `[r, s]` contains `√η`, and `n` is at least `n⁺`. -/
structure Good (lo hi ν η r s n : K) : Prop where
  r_nonneg : 0 ≤ r
  r_sq : r ^ 2 ≤ η
  s_nonneg : 0 ≤ s
  s_sq : η ≤ s ^ 2
  w_pos : 0 < ww ν s yv
  w_pos' : 0 < ww ν s (-yv)
  d_nonneg : 0 ≤ ν + s * b1d (-yv)
  n_nonneg : 0 ≤ n
  n_sq : 20 + n6 ν ^ 2 + 130 * (4 * (1 - lo)) ≤ n ^ 2
  num_nonneg : 0 ≤ numU ν r s n
  h1_nonneg : 0 ≤ h1U ν s
  pi_pos : 0 < piL ν s
  dL_pos : 0 < dL lo hi ν r s n
  quad : (0 ≤ qA hi (dL lo hi ν r s n) ∧ 0 ≤ qB hi ν (dL lo hi ν r s n)) ∨
    (0 < qA hi (dL lo hi ν r s n) ∧
      qB hi ν (dL lo hi ν r s n) ^ 2 < 4 * qA hi (dL lo hi ν r s n) * (293 / 540) ^ 2)

end Robinson.Cells
