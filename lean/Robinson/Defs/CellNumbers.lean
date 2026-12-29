/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Core

/-!
# The numbers of Lemma 4.8, and its statement

The chain of numbers from `ν⁺` to `δ` that Lemma 4.8 uses on each of its 256 cells. The proofs of Section 4
use them. The compared theorems do not.
-/

@[expose] public section

namespace Robinson

/-! ## The numbers of Lemma 4.8

`νp`, `ηp`, `np` stand for the numbers `ν⁺`, `η⁺`, `n⁺` of the paper, and `ρm`, `ρp` for the ends
`ρ₋`, `ρ₊` of a cell. A name that ends in `Of` is a function of `ν⁺`, `η⁺`, `n⁺`, and the name
without `Of` is its value on the cell `[ρ₋, ρ₊]`. -/

/-- The number `y₀ = 17/80` (Section 4). -/
noncomputable def y0 : ℝ := 17 / 80

/-- `N₊(x) = x (1 + ⅔ x)`. -/
noncomputable def Nplus (x : ℝ) : ℝ := x * (1 + 2 / 3 * x)

/-- `B₁(x) = (16/15) x²/(1 - 2x)`. -/
noncomputable def B1 (x : ℝ) : ℝ := 16 / 15 * (x ^ 2 / (1 - 2 * x))

/-- `B₂(x) = (256/243) x⁴/(1 - ⅔x)² + (4096/3645) x⁵/((1 - ⅔x)² (1 - 2x))`. -/
noncomputable def B2 (x : ℝ) : ℝ :=
  256 / 243 * (x ^ 4 / (1 - 2 / 3 * x) ^ 2) +
    4096 / 3645 * (x ^ 5 / ((1 - 2 / 3 * x) ^ 2 * (1 - 2 * x)))

/-- The function `ς(y) = 16y²/(3(1 - 4y²)²) + 4y²/(1 - 4y²)` of Lemma 4.4(ii). -/
noncomputable def epsOf (y : ℝ) : ℝ :=
  16 * y ^ 2 / (3 * (1 - 4 * y ^ 2) ^ 2) + 4 * y ^ 2 / (1 - 4 * y ^ 2)

/-- The number `ς = ς(y₀)`. -/
noncomputable def epsY0 : ℝ := epsOf y0

/-- The odd part `Z_odd(x) = ½ (Z(x) - Z(-x))` of `Z`. -/
noncomputable def oddPart (Z : ℝ → ℝ) (x : ℝ) : ℝ := (Z x - Z (-x)) / 2

/-- The even part `Z_even(x) = ½ (Z(x) + Z(-x))` of `Z`. -/
noncomputable def evenPart (Z : ℝ → ℝ) (x : ℝ) : ℝ := (Z x + Z (-x)) / 2

/-- `𝔥[Z] = Z_odd(y₀)/y₀`. -/
noncomputable def frakH (Z : ℝ → ℝ) : ℝ := oddPart Z y0 / y0

/-- `𝔴[Z] = (y₀ Z_odd'(y₀) + (7/3) Z_odd(y₀))/y₀³ + Z_even'(y₀)/(2y₀³)`. -/
noncomputable def frakW (Z : ℝ → ℝ) : ℝ :=
  (y0 * deriv (oddPart Z) y0 + 7 / 3 * oddPart Z y0) / y0 ^ 3 +
    deriv (evenPart Z) y0 / (2 * y0 ^ 3)

/-- `ν⁺ = max(20/29, 2 - (8/3) ρ₋)`. -/
noncomputable def nuPlus (ρm : ℝ) : ℝ := max (20 / 29) (2 - 8 / 3 * ρm)

/-- `η⁺ = min(1, 4 max ρ(1 - ρ))` with the maximum over `ρ₋ ≤ ρ ≤ ρ₊`, written as a supremum. -/
noncomputable def etaPlus (ρm ρp : ℝ) : ℝ :=
  min 1 (4 * sSup ((fun ρ => ρ * (1 - ρ)) '' Set.Icc ρm ρp))

/-- The number `ϰ⁺ = 4 (1 - ρ₋)`. -/
noncomputable def ePlus (ρm : ℝ) : ℝ := 4 * (1 - ρm)

/-- The sum `(ν⁺)⁴ + (4/3)(ν⁺)³`, which occurs twice in `T⁺`. The paper has no letter for it. -/
noncomputable def calVOf (νp : ℝ) : ℝ := νp ^ 4 + 4 / 3 * νp ^ 3

/-- `T⁺ = (2(ν⁺)³ + (20/3)(ν⁺)² + (32/9)ν⁺ + (16/3) v y₀²) / (1 - (4/3)ν⁺y₀² - v y₀⁴)` with
`v = (ν⁺)⁴ + (4/3)(ν⁺)³`, as a function of `ν⁺`. -/
noncomputable def TPlusOf (νp : ℝ) : ℝ :=
  (2 * νp ^ 3 + 20 / 3 * νp ^ 2 + 32 / 9 * νp + 16 / 3 * calVOf νp * y0 ^ 2) /
    (1 - 4 / 3 * νp * y0 ^ 2 - calVOf νp * y0 ^ 4)

/-- `Π̂₋ = (1 - min(20/9, (ν⁺)² + (4/3)ν⁺) y₀²) / (1 + (ν⁺)² y₀²)²` as a function of `ν⁺`. -/
noncomputable def PihatLowOf (νp : ℝ) : ℝ :=
  (1 - min (20 / 9) (νp ^ 2 + 4 / 3 * νp) * y0 ^ 2) / (1 + νp ^ 2 * y0 ^ 2) ^ 2

/-- `Z₆(x) = (20/33)(4/3)⁶ x⁷ / ((1 - ⅔x)³ (1 - 2x) (1 - ν⁺x)³)` with `ν⁺` as a variable. -/
noncomputable def Z6Of (νp : ℝ) (x : ℝ) : ℝ :=
  20 / 33 * (4 / 3) ^ 6 * (x ^ 7 / ((1 - 2 / 3 * x) ^ 3 * (1 - 2 * x) * (1 - νp * x) ^ 3))

/-- `N₆ = (𝔴[Z₆] + T⁺ 𝔥[Z₆]) / Π̂₋` as a function of `ν⁺`. -/
noncomputable def N6Of (νp : ℝ) : ℝ :=
  (frakW (Z6Of νp) + TPlusOf νp * frakH (Z6Of νp)) / PihatLowOf νp

/-- The value of `N₆` on a cell with left end `ρ₋`. -/
noncomputable def N6 (ρm : ℝ) : ℝ := N6Of (nuPlus ρm)

/-- The number `20 + N₆²` on a cell with left end `ρ₋`. The paper has no letter for it. -/
noncomputable def Mcap (ρm : ℝ) : ℝ := 20 + N6 ρm ^ 2

/-- The function `1 - ν⁺x` with `ν⁺` as a variable. The paper has no letter for it. -/
noncomputable def faOf (νp : ℝ) (x : ℝ) : ℝ := 1 - νp * x

/-- `𝒴(x) = 1 - ν⁺x - √η⁺ B₁(x)` with `ν⁺` and `η⁺` as variables. -/
noncomputable def fdOf (νp ηp : ℝ) (x : ℝ) : ℝ := faOf νp x - Real.sqrt ηp * B1 x

/-- `Z₁ = N₊ B₁ [1/((1 - ν⁺x)² 𝒴) + 1/((1 - ν⁺x) 𝒴²)]` with `ν⁺` and `η⁺` as variables. -/
noncomputable def Z1Of (νp ηp : ℝ) (x : ℝ) : ℝ :=
  Nplus x * B1 x * (1 / (faOf νp x ^ 2 * fdOf νp ηp x) + 1 / (faOf νp x * fdOf νp ηp x ^ 2))

/-- `Z₂ = N₊ B₂ [2/((1 - ν⁺x)³ 𝒴) + 1/((1 - ν⁺x)² 𝒴²)]` with `ν⁺` and `η⁺` as variables. -/
noncomputable def Z2Of (νp ηp : ℝ) (x : ℝ) : ℝ :=
  Nplus x * B2 x * (2 / (faOf νp x ^ 3 * fdOf νp ηp x) + 1 / (faOf νp x ^ 2 * fdOf νp ηp x ^ 2))

/-- `Π₋ = Π̂₋ - √η⁺ 𝔥[Z₁]` as a function of `ν⁺` and `η⁺`. The paper takes the larger one of this number and
`1 - ς`. The bound `1 - ς` needs de Branges' theorem and is not needed: with this smaller `Π₋` the numbers `Λ` are
larger, and Lemma 4.8 holds with them too. -/
noncomputable def PiLowOf (νp ηp : ℝ) : ℝ :=
  PihatLowOf νp - Real.sqrt ηp * frakH (Z1Of νp ηp)

/-- `Λ = (𝔴[Z₂] + T⁺ 𝔥[Z₂] + n⁺ 𝔥[Z₁]) / Π₋` as a function of `ν⁺`, `η⁺` and `n⁺`. -/
noncomputable def LamOf (νp ηp np : ℝ) : ℝ :=
  (frakW (Z2Of νp ηp) + TPlusOf νp * frakH (Z2Of νp ηp) + np * frakH (Z1Of νp ηp)) / PiLowOf νp ηp

/-- The function `1 - ν⁺x` on a cell with left end `ρ₋`. -/
noncomputable def fa (ρm : ℝ) (x : ℝ) : ℝ := faOf (nuPlus ρm) x

/-- The function `𝒴(x)` on the cell `[ρ₋, ρ₊]`. -/
noncomputable def fd (ρm ρp : ℝ) (x : ℝ) : ℝ := fdOf (nuPlus ρm) (etaPlus ρm ρp) x

/-- The number `Π₋` on the cell `[ρ₋, ρ₊]`. -/
noncomputable def PiLow (ρm ρp : ℝ) : ℝ := PiLowOf (nuPlus ρm) (etaPlus ρm ρp)

/-- The number `n⁺ = (20 + N₆² + 130 ϰ⁺)^{1/2}` on a cell with left end `ρ₋`. -/
noncomputable def nPlus (ρm : ℝ) : ℝ := Real.sqrt (Mcap ρm + 130 * ePlus ρm)

/-- The number `Λ` on the cell `[ρ₋, ρ₊]`. -/
noncomputable def Lam (ρm ρp : ℝ) : ℝ := LamOf (nuPlus ρm) (etaPlus ρm ρp) (nPlus ρm)

/-- The number `δ = (1/y₀²)(22/25 + (21/100) ρ₋) - ρ₊ Λ` on the cell `[ρ₋, ρ₊]`. -/
noncomputable def dcap (ρm ρp : ℝ) : ℝ := 1 / y0 ^ 2 * (22 / 25 + 21 / 100 * ρm) - ρp * Lam ρm ρp

/-- The statement of Lemma 4.8, which is proved in `Proofs/Cells/Lemma48.lean`.
For each of the 256 cells `[ρ₋, ρ₊] = [i/256, (i+1)/256]`, `0 ≤ i ≤ 255`: the functions `1 - ν⁺x`
and `𝒴(x)` are positive at `x = y₀` and at `x = -y₀`, `Π₋ > 0`, and for every `ϰ ∈ [0, ϰ⁺]` (the
variable `e`) `293/540 + δϰ > 0` and `(293/540 + δϰ)² - ρ₊ ϰ (20 + N₆² + 130ϰ) > 0`. -/
def CellInequalities : Prop :=
  ∀ i : ℕ, i ≤ 255 →
    (0 < fa ((i : ℝ) / 256) y0 ∧ 0 < fa ((i : ℝ) / 256) (-y0) ∧
        0 < fd ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) y0 ∧
        0 < fd ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) (-y0)) ∧
      0 < PiLow ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) ∧
      ∀ e : ℝ, 0 ≤ e → e ≤ ePlus ((i : ℝ) / 256) →
        0 < 293 / 540 + dcap ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) * e ∧
          0 < (293 / 540 + dcap ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) * e) ^ 2 -
            ((i : ℝ) + 1) / 256 * e * (Mcap ((i : ℝ) / 256) + 130 * e)

end Robinson
