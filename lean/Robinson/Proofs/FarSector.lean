/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Far

/-!
# Lemma 6.2 from its four steps

The proof follows the one of another mathematician (private communication, 2026).
-/

@[expose] public section

namespace Robinson.Proofs

/-- Lemma 6.2: `b₂ r₁ + b₃ √(1 - r₁²) - log cos(b₁ r₁) < ϖ = 211/200` for `0 ≤ c ≤ 383/1000` and `0 ≤ r₁ ≤ 1`. -/
theorem far_sector_from
    (hRatio : ∀ c : ℝ, 0 ≤ c → c ≤ 383 / 1000 →
      0 ≤ 2 * uo c ∧ 2 * uo c ≤ 317 / 1000 ∧ 0 < b1 c ∧
        84 / 100 * b1 c ≤ 2 * vo c ∧ 2 * vo c ≤ b1 c)
    (hAngle : ∀ k X r : ℝ, 84 / 100 ≤ k → k ≤ 1 → 0 ≤ X → X ≤ 317 / 1000 → 0 ≤ r → r ≤ 1 →
      k * X * r - Real.log (Real.cos (Real.sqrt (Llog3 ^ 2 - X ^ 2) * r)) ≤
        317 / 1000 * k * r - Real.log (Real.cos (1052 / 1000 * r)))
    (hRadius : ∀ k r : ℝ, 84 / 100 ≤ k → k ≤ 1 → 0 ≤ r → r ≤ 1 →
      317 / 1000 * k * r + 1099 / 1000 * Real.sqrt (1 - k ^ 2) * Real.sqrt (1 - r ^ 2) -
        Real.log (Real.cos (1052 / 1000 * r)) < 10547 / 10000) :
    ∀ c : ℝ, 0 ≤ c → c ≤ 383 / 1000 → ∀ r₁ : ℝ, 0 ≤ r₁ → r₁ ≤ 1 →
      b2 c * r₁ + b3 c * Real.sqrt (1 - r₁ ^ 2) - Real.log (Real.cos (b1 c * r₁)) < Tfar := by
  intro c hc0 hc1 r₁ hr0 hr1
  rcases hRatio c hc0 hc1 with ⟨hX0, hX1, hb, hv0, hv1⟩
  let k : ℝ := (2 * vo c) / b1 c
  have hk0 : (84 / 100 : ℝ) ≤ k := by
    dsimp only [k]
    exact (le_div_iff₀ hb).2 hv0
  have hk1 : k ≤ 1 := by
    dsimp only [k]
    apply (div_le_iff₀ hb).2
    simpa only [one_mul] using hv1
  have hkb : k * b1 c = 2 * vo c := by
    dsimp only [k]
    exact div_mul_cancel₀ _ (ne_of_gt hb)
  have hb_sq : b1 c ^ 2 = Llog3 ^ 2 - 4 * uo c ^ 2 := by
    have hpos : 0 < Llog3 ^ 2 - 4 * uo c ^ 2 :=
      Real.sqrt_pos.mp hb
    exact Real.sq_sqrt hpos.le
  have hb2 : b2 c = k * (2 * uo c) := by
    dsimp only [b2, k]
    ring
  have hrad_eq :
      Llog3 ^ 2 - 4 * uo c ^ 2 - 4 * vo c ^ 2 =
        b1 c ^ 2 * (1 - k ^ 2) := by
    calc
      Llog3 ^ 2 - 4 * uo c ^ 2 - 4 * vo c ^ 2
          = b1 c ^ 2 - (2 * vo c) ^ 2 := by
              rw [hb_sq]
              ring
      _ = b1 c ^ 2 - (k * b1 c) ^ 2 := by rw [hkb]
      _ = b1 c ^ 2 * (1 - k ^ 2) := by ring
  have hb3 : b3 c = Llog3 * Real.sqrt (1 - k ^ 2) := by
    unfold b3
    rw [hrad_eq, Real.sqrt_mul (sq_nonneg (b1 c)),
      Real.sqrt_sq (le_of_lt hb)]
    field_simp [ne_of_gt hb] <;> ring
  have hsqrt :
      Real.sqrt (Llog3 ^ 2 - (2 * uo c) ^ 2) = b1 c := by
    unfold b1
    congr 1
    ring
  have hL : Llog3 ≤ (1099 / 1000 : ℝ) := by
    unfold Llog3
    linarith only [Real.log_three_lt_d9]
  have hB :
      b3 c * Real.sqrt (1 - r₁ ^ 2) ≤
        1099 / 1000 * Real.sqrt (1 - k ^ 2) *
          Real.sqrt (1 - r₁ ^ 2) := by
    rw [hb3]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have ha := hAngle k (2 * uo c) r₁ hk0 hk1 hX0 hX1 hr0 hr1
  rw [hsqrt] at ha
  have hradius := hRadius k r₁ hk0 hk1 hr0 hr1
  rw [hb2]
  unfold Tfar
  linarith only [ha, hB, hradius]

end Robinson.Proofs
