/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Proofs.FarNumbers
public import Robinson.Proofs.FarRatio
public import Robinson.Proofs.FarAngle
public import Robinson.Proofs.FarRadius
public import Robinson.Proofs.FarSector
public import Robinson.Proofs.FarRemainder

/-!
# Lemmas 6.2 and 6.4

The proofs follow those of another mathematician (private communication, 2026).
-/

@[expose] public section

namespace Robinson.Proofs

/-- Lemma 6.2: `b₂ r₁ + b₃ √(1 - r₁²) - log cos(b₁ r₁) < 211/200` for `0 ≤ c ≤ 383/1000`, `0 ≤ r₁ ≤ 1`. -/
theorem lem_6_2_proved : ∀ c : ℝ, 0 ≤ c → c ≤ 383 / 1000 → ∀ r₁ : ℝ, 0 ≤ r₁ → r₁ ≤ 1 →
    b2 c * r₁ + b3 c * Real.sqrt (1 - r₁ ^ 2) - Real.log (Real.cos (b1 c * r₁)) < Tfar :=
  far_sector_from
    (fun c h0 h1 => far_ratio far_artanh_bound far_arctan_zero far_arctan_end far_arctan_le_one c h0 h1)
    (fun k X r hk0 hk1 hX0 hX1 hr0 hr1 => far_angle far_tan_bound k X r hk0 hk1 hX0 hX1 hr0 hr1)
    (fun k r hk0 hk1 hr0 hr1 => far_radius far_logcos_a far_logcos_b far_logcos_c k r hk0 hk1 hr0 hr1)

/-- Lemma 6.4: `√((U_R + A_R)(V_R + B_R)) + √((U_R - A_R)(V_R - B_R)) < 173/250` for `0 ≤ c ≤ 383/1000`. -/
theorem lem_6_4_proved : ∀ c : ℝ, 0 ≤ c → c ≤ 383 / 1000 → Rbound c < 173 / 250 := far_remainder

end Robinson.Proofs
