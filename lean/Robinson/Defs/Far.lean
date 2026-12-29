/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Objects
public import Robinson.Defs.Basic

/-!
# The explicit functions of Section 6

The functions of `c = cos(θ/2)` in Lemmas 6.2 and 6.4.
-/

@[expose] public section

namespace Robinson

open Complex

/-- `L = log 3` (Section 6). -/
noncomputable def Llog3 : ℝ := Real.log 3

/-- `u_o = ½ artanh(4c/5)` (Section 6). -/
noncomputable def uo (c : ℝ) : ℝ := (1 / 2) * Real.artanh (4 * c / 5)

/-- `v_o = ½ arctan((4/3) √(1 - c²))` (Section 6). -/
noncomputable def vo (c : ℝ) : ℝ := (1 / 2) * Real.arctan ((4 / 3) * Real.sqrt (1 - c ^ 2))

/-- `b₁ = √(L² - 4u_o²)` (Section 6). -/
noncomputable def b1 (c : ℝ) : ℝ := Real.sqrt (Llog3 ^ 2 - 4 * uo c ^ 2)

/-- `b₂ = 4 u_o v_o / b₁` (Section 6). -/
noncomputable def b2 (c : ℝ) : ℝ := 4 * uo c * vo c / b1 c

/-- `b₃ = L √(L² - 4u_o² - 4v_o²) / b₁` (Section 6). -/
noncomputable def b3 (c : ℝ) : ℝ := Llog3 * Real.sqrt (Llog3 ^ 2 - 4 * uo c ^ 2 - 4 * vo c ^ 2) / b1 c

/-- The number `ϖ = 211/200` of Lemma 6.2. -/
noncomputable def Tfar : ℝ := 211 / 200

/-- `U_R = 4/9` (Section 6). -/
noncomputable def U0 : ℝ := 4 / 9

/-- `V_R = log(4/3)` (Section 6). -/
noncomputable def V0 : ℝ := Real.log (4 / 3)

/-- The number `¼` in `z² = -¼e^{-iε}` and in `A_R`, `B_R` (Section 6). The paper has no letter for it. -/
noncomputable def xfar : ℝ := 1 / 4

/-- `e^{-iε} = 1 - 2c² - 2ic√(1 - c²)` (Section 6); `e^{iε}` is its inverse. -/
noncomputable def emeps (c : ℝ) : ℂ := ((1 - 2 * c ^ 2 : ℝ) : ℂ) - 2 * I * ((c * Real.sqrt (1 - c ^ 2) : ℝ) : ℂ)

/-- `A_R = Re(-x/(1 + x e^{-iε})²)` with `x = ¼`. The paper writes the same number as `Re(-4/(4 + e^{-iε})²)` (Section
6), and the theorem `sec6_A0_printed` says that the two are equal. -/
noncomputable def A0 (c : ℝ) : ℝ := (-(xfar : ℂ) / (1 + (xfar : ℂ) * emeps c) ^ 2).re

/-- `B_R = Re(-e^{iε} log(1 + x e^{-iε}))` with `x = ¼` and the principal logarithm (Section 6). -/
noncomputable def B0 (c : ℝ) : ℝ := (-(emeps c)⁻¹ * log (1 + (xfar : ℂ) * emeps c)).re

/-- The left side of Lemma 6.4: `√((U_R + A_R)(V_R + B_R)) + √((U_R - A_R)(V_R - B_R))` (Section 6). -/
noncomputable def Rbound (c : ℝ) : ℝ :=
  Real.sqrt ((U0 + A0 c) * (V0 + B0 c)) + Real.sqrt ((U0 - A0 c) * (V0 - B0 c))

end Robinson
