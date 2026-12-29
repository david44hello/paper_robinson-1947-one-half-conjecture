/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Objects
public import Robinson.Defs.Basic

/-!
# The explicit functions of Section 4

Functions of `τ` and of the number `c`, where `2c` is the second coefficient of the Koebe transform at
the midpoint of the pair `-τ ± iy`, and more numbers for Lemma 4.8.
-/

@[expose] public section

namespace Robinson

open Complex

/-- The number `Ψ = 1 - τ²` (Section 4). -/
noncomputable def vτ (τ : ℝ) : ℝ := 1 - τ ^ 2

/-- The number `τ₁ = τ/Ψ` (Section 4). -/
noncomputable def βτ (τ : ℝ) : ℝ := τ / vτ τ

/-- The number `y² = ¼ - τ²` (Section 4). -/
noncomputable def ysq (τ : ℝ) : ℝ := 1 / 4 - τ ^ 2

/-- `y = √(¼ - τ²)` (Section 4). -/
noncomputable def yτ (τ : ℝ) : ℝ := Real.sqrt (ysq τ)

/-- `ν = (c - τ)/Ψ` (Section 4). -/
noncomputable def nuτ (τ : ℝ) (c : ℂ) : ℂ := (c - τ) / (vτ τ : ℂ)

/-- The number `Q_0 = 2(1 - 2τc)/Ψ` (Lemma 4.2). -/
noncomputable def Dτ (τ : ℝ) (c : ℂ) : ℂ := 2 * (1 - 2 * τ * c) / (vτ τ : ℂ)

/-- `Q̂(τ, c) = (Q_0 - y²(6ν² + 8τ₁ν - 4τν³ - 6ττ₁ν²)) / ((1 + ν²y²)(1 - ν(ν + 2τ₁)y²))` (Lemma 4.3). -/
noncomputable def Qhat (τ : ℝ) (c : ℂ) : ℂ :=
  let ν := nuτ τ c
  let β : ℂ := βτ τ
  let y2 : ℂ := ysq τ
  (Dτ τ c - y2 * (6 * ν ^ 2 + 8 * β * ν - 4 * τ * ν ^ 3 - 6 * τ * β * ν ^ 2)) /
    ((1 + ν ^ 2 * y2) * (1 - ν * (ν + 2 * β) * y2))

/-- `Π̂_o(iy) = (1 - ν(ν + 2τ₁)y²) / (1 + ν²y²)²` (Section 4). -/
noncomputable def PihatO (τ : ℝ) (c : ℂ) : ℂ :=
  let ν := nuτ τ c
  (1 - ν * (ν + 2 * (βτ τ : ℂ)) * (ysq τ : ℂ)) / (1 + ν ^ 2 * (ysq τ : ℂ)) ^ 2

/-- `T̂ = (-4τν³ + (6 + 2τ²/Ψ)ν² + (4τ/Ψ²)ν - Q_0(ν⁴ + 2τ₁ν³)y²) / (1 - 2τ₁νy² - (ν⁴ + 2τ₁ν³)y⁴)` (Section 4). -/
noncomputable def That (τ : ℝ) (c : ℂ) : ℂ :=
  let ν := nuτ τ c
  let β : ℂ := βτ τ
  let v : ℂ := vτ τ
  let y2 : ℂ := ysq τ
  (-4 * τ * ν ^ 3 + (6 + 2 * τ ^ 2 / v) * ν ^ 2 + 4 * τ / v ^ 2 * ν - Dτ τ c * (ν ^ 4 + 2 * β * ν ^ 3) * y2) /
    (1 - 2 * β * ν * y2 - (ν ^ 4 + 2 * β * ν ^ 3) * y2 ^ 2)

/-- The value `Q_k(τ) = (½ - τ) / (¾ (5/4 + 2τ))` of the Koebe function (Lemma 4.3). -/
noncomputable def Qk (τ : ℝ) : ℝ := (1 / 2 - τ) / ((3 / 4) * (5 / 4 + 2 * τ))

/-- `m(ρ) = 22/25 + (21/100) ρ` (Lemma 4.3). -/
noncomputable def mρ (ρ : ℝ) : ℝ := 22 / 25 + 21 / 100 * ρ

/-- The number `ϰ = 2(1 - Re c)` (Section 4). -/
noncomputable def edef (c : ℂ) : ℝ := 2 * (1 - c.re)

/-- `η = 1 - |c|²` (Section 4). -/
noncomputable def etadef (c : ℂ) : ℝ := 1 - ‖c‖ ^ 2

/-- The point `ξ = iy` (Lemma 4.5(i)). -/
noncomputable def xiτ (τ : ℝ) : ℂ := I * (yτ τ : ℂ)

/-- `Π̂(ξ) = ξ(1 + τ₁ξ)/(1 - νξ)²` (Lemma 4.5(i)). -/
noncomputable def Pihat (τ : ℝ) (c : ℂ) (ξ : ℂ) : ℂ := ξ * (1 + (βτ τ : ℂ) * ξ) / (1 - nuτ τ c * ξ) ^ 2

/-- `Π_j(ξ) = -2 ξ^{j+1} (1 + τ₁ξ)^{2-j} / (Ψ^j (1 - νξ)³)` (Lemma 4.5(i)). -/
noncomputable def PiJ (τ : ℝ) (c : ℂ) (j : ℕ) (ξ : ℂ) : ℂ :=
  -2 * ξ ^ (j + 1) * (1 + (βτ τ : ℂ) * ξ) ^ ((2 : ℤ) - j) / ((vτ τ : ℂ) ^ j * (1 - nuτ τ c * ξ) ^ 3)

/-- `T_j = -(1/y²) · ((-τ + ξ)Π_j'(ξ) + (τ + ξ)Π_j'(-ξ) - (Q̂(τ, c) - 1)(Π_j(ξ) - Π_j(-ξ))) / (Π̂(ξ) - Π̂(-ξ))` at
`ξ = iy` (Lemma 4.5(i)). -/
noncomputable def TJ (τ : ℝ) (c : ℂ) (j : ℕ) : ℂ :=
  (-1 / (ysq τ : ℂ)) *
    (((-(τ : ℂ) + xiτ τ) * deriv (PiJ τ c j) (xiτ τ) + ((τ : ℂ) + xiτ τ) * deriv (PiJ τ c j) (-xiτ τ) -
        (Qhat τ c - 1) * (PiJ τ c j (xiτ τ) - PiJ τ c j (-xiτ τ))) /
      (Pihat τ c (xiτ τ) - Pihat τ c (-xiτ τ)))

/-! ## Numbers of Lemma 4.8 -/

/-- The sum `(ν⁺)⁴ + (4/3)(ν⁺)³` on a cell with left end `ρ₋`. -/
noncomputable def calV (ρm : ℝ) : ℝ := calVOf (nuPlus ρm)

/-- The number `T⁺` on a cell with left end `ρ₋`. -/
noncomputable def TPlus (ρm : ℝ) : ℝ := TPlusOf (nuPlus ρm)

/-- The number `Π̂₋` on a cell with left end `ρ₋`. -/
noncomputable def PihatLow (ρm : ℝ) : ℝ := PihatLowOf (nuPlus ρm)

/-- The function `Z₆` on a cell with left end `ρ₋`. -/
noncomputable def Z6 (ρm : ℝ) (x : ℝ) : ℝ := Z6Of (nuPlus ρm) x

/-- The function `Z₁` on the cell `[ρ₋, ρ₊]`. -/
noncomputable def Z1 (ρm ρp : ℝ) (x : ℝ) : ℝ := Z1Of (nuPlus ρm) (etaPlus ρm ρp) x

/-- The function `Z₂` on the cell `[ρ₋, ρ₊]`. -/
noncomputable def Z2 (ρm ρp : ℝ) (x : ℝ) : ℝ := Z2Of (nuPlus ρm) (etaPlus ρm ρp) x

/-- The left side `(293/540 + δϰ)² - ρ₊ ϰ (20 + N₆² + 130ϰ)` of the second inequality of Lemma 4.8, for the cell
`[i/256, (i+1)/256]` and with the variable `e` for `ϰ`. -/
noncomputable def cellQuad (i : ℕ) (e : ℝ) : ℝ :=
  (293 / 540 + dcap ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) * e) ^ 2 -
    ((i : ℝ) + 1) / 256 * e * (Mcap ((i : ℝ) / 256) + 130 * e)

end Robinson
