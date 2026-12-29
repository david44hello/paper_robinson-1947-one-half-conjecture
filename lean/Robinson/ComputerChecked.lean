/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Objects

/-!
# The eleven bands of Lemma 7.6

The paper proves Lemma 7.6 with interval arithmetic (Arb) on eleven bands of the angle `θ`, which is
in degrees here. Each band is a proposition. None of them is proved in Lean. The two theorems at the
end say that the five bands of part (i) give `Check_7_6_i` and the six bands of part (ii) give
`Check_7_6_ii`.
-/

@[expose] public section

namespace Robinson

/-- The band `[50.3°, 55°]` of Lemma 7.6(i), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_F(θ, α, ψ, ω) > 0` for `50.3 ≤ θ ≤ 55`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band01 : Prop := ∀ θ : ℝ, 50.3 ≤ θ → θ ≤ 55 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiS θ α ψ ω

/-- The band `[55°, 60°]` of Lemma 7.6(i), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_F(θ, α, ψ, ω) > 0` for `55 ≤ θ ≤ 60`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band02 : Prop := ∀ θ : ℝ, 55 ≤ θ → θ ≤ 60 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiS θ α ψ ω

/-- The band `[60°, 70°]` of Lemma 7.6(i), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_F(θ, α, ψ, ω) > 0` for `60 ≤ θ ≤ 70`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band03 : Prop := ∀ θ : ℝ, 60 ≤ θ → θ ≤ 70 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiS θ α ψ ω

/-- The band `[70°, 80°]` of Lemma 7.6(i), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_F(θ, α, ψ, ω) > 0` for `70 ≤ θ ≤ 80`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band04 : Prop := ∀ θ : ℝ, 70 ≤ θ → θ ≤ 80 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiS θ α ψ ω

/-- The band `[80°, 90°]` of Lemma 7.6(i), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_F(θ, α, ψ, ω) > 0` for `80 ≤ θ ≤ 90`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band05 : Prop := ∀ θ : ℝ, 80 ≤ θ → θ ≤ 90 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiS θ α ψ ω

/-- The band `[90°, 95°]` of Lemma 7.6(ii), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_rel(θ, α, ψ, ω) > 0` for `90 ≤ θ ≤ 95`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band06 : Prop := ∀ θ : ℝ, 90 ≤ θ → θ ≤ 95 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiP θ α ψ ω

/-- The band `[95°, 100°]` of Lemma 7.6(ii), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_rel(θ, α, ψ, ω) > 0` for `95 ≤ θ ≤ 100`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band07 : Prop := ∀ θ : ℝ, 95 ≤ θ → θ ≤ 100 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiP θ α ψ ω

/-- The band `[100°, 105°]` of Lemma 7.6(ii), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_rel(θ, α, ψ, ω) > 0` for `100 ≤ θ ≤ 105`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band08 : Prop := ∀ θ : ℝ, 100 ≤ θ → θ ≤ 105 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiP θ α ψ ω

/-- The band `[105°, 115°]` of Lemma 7.6(ii), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_rel(θ, α, ψ, ω) > 0` for `105 ≤ θ ≤ 115`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band09 : Prop := ∀ θ : ℝ, 105 ≤ θ → θ ≤ 115 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiP θ α ψ ω

/-- The band `[115°, 125°]` of Lemma 7.6(ii), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_rel(θ, α, ψ, ω) > 0` for `115 ≤ θ ≤ 125`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band10 : Prop := ∀ θ : ℝ, 115 ≤ θ → θ ≤ 125 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiP θ α ψ ω

/-- The band `[125°, 135°]` of Lemma 7.6(ii), which the paper proves with interval arithmetic (Arb). It is not proved in
Lean. `Φ_rel(θ, α, ψ, ω) > 0` for `125 ≤ θ ≤ 135`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_band11 : Prop := ∀ θ : ℝ, 125 ≤ θ → θ ≤ 135 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiP θ α ψ ω

/-- The five bands of Lemma 7.6(i) give the whole range `[50.3°, 90°]`. -/
theorem check_7_6_i_of_bands (h1 : Check_7_6_band01) (h2 : Check_7_6_band02)
    (h3 : Check_7_6_band03) (h4 : Check_7_6_band04) (h5 : Check_7_6_band05) : Check_7_6_i := by
  intro θ ha hb α ψ ω hX
  rcases le_total θ 55 with h55 | h55
  · exact h1 θ ha h55 α ψ ω hX
  rcases le_total θ 60 with h60 | h60
  · exact h2 θ h55 h60 α ψ ω hX
  rcases le_total θ 70 with h70 | h70
  · exact h3 θ h60 h70 α ψ ω hX
  rcases le_total θ 80 with h80 | h80
  · exact h4 θ h70 h80 α ψ ω hX
  · exact h5 θ h80 hb α ψ ω hX

/-- The six bands of Lemma 7.6(ii) give the whole range `[90°, 135°]`. -/
theorem check_7_6_ii_of_bands (h6 : Check_7_6_band06) (h7 : Check_7_6_band07)
    (h8 : Check_7_6_band08) (h9 : Check_7_6_band09) (h10 : Check_7_6_band10)
    (h11 : Check_7_6_band11) : Check_7_6_ii := by
  intro θ ha hb α ψ ω hX
  rcases le_total θ 95 with h95 | h95
  · exact h6 θ ha h95 α ψ ω hX
  rcases le_total θ 100 with h100 | h100
  · exact h7 θ h95 h100 α ψ ω hX
  rcases le_total θ 105 with h105 | h105
  · exact h8 θ h100 h105 α ψ ω hX
  rcases le_total θ 115 with h115 | h115
  · exact h9 θ h105 h115 α ψ ω hX
  rcases le_total θ 125 with h125 | h125
  · exact h10 θ h115 h125 α ψ ω hX
  · exact h11 θ h125 hb α ψ ω hX

end Robinson
