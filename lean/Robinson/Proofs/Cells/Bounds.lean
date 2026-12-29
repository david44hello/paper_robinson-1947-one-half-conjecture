/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Proofs.Cells.Formulas

/-!
# Lemma 4.8: bounds that are monotone in `√η⁺`

Here `t` is the number `√η⁺`, and `r ≤ t ≤ s` with rational `r` and `s`.
-/

@[expose] public section

namespace Robinson.Cells

/-- The signs of the values at `±17/80` that the bounds use. -/
theorem signs : (0 : ℝ) < b1 yv ∧ (0 : ℝ) < b1 (-yv) ∧ (0 : ℝ) < b1d yv ∧ b1d (-yv) < (0 : ℝ) ∧
    (0 : ℝ) < nP yv ∧ nP (-yv) < (0 : ℝ) ∧ (0 : ℝ) < gg yv ∧ gg (-yv) < (0 : ℝ) ∧
    (0 : ℝ) < ggd yv ∧ (0 : ℝ) < ggd (-yv) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [yv, nP, b1, b1d, b2, b2d, gg, ggd]

/-- `𝒴` decreases when `√η⁺` grows. -/
theorem ww_anti (ν t s x : ℝ) (hx : 0 ≤ b1 x) (hts : t ≤ s) : ww ν s x ≤ ww ν t x := by
  have h := mul_le_mul_of_nonneg_right hts hx
  unfold ww
  linarith

/-- The bracket of `Z₁` grows when `𝒴` decreases. -/
theorem k1_anti (a w w' : ℝ) (ha : 0 < a) (hw : 0 < w') (h : w' ≤ w) : k1 a w ≤ k1 a w' := by
  have h' : 0 < w := hw.trans_le h
  unfold k1
  gcongr

/-- The bracket of `Z₂` grows when `𝒴` decreases. -/
theorem k2_anti (a w w' : ℝ) (ha : 0 < a) (hw : 0 < w') (h : w' ≤ w) : k2 a w ≤ k2 a w' := by
  have h' : 0 < w := hw.trans_le h
  unfold k2
  gcongr

/-- The derivative of the bracket of `Z₂` grows when `𝒴` decreases and `-𝒴'` grows. -/
theorem k2d_mono (ν a w w' d d' : ℝ) (hν : 0 ≤ ν) (ha : 0 < a) (hw : 0 < w') (h : w' ≤ w)
    (hd : 0 ≤ d) (hdd : d ≤ d') : k2d ν a w d ≤ k2d ν a w' d' := by
  have h' : 0 < w := hw.trans_le h
  have hd' : 0 ≤ d' := hd.trans hdd
  unfold k2d
  gcongr

/-- The number `1 - ν⁺y₀` is positive. -/
theorem a_pos (ν : ℝ) (hν2 : ν ≤ 2) : (0 : ℝ) < 1 - ν * yv := by
  have hy : (yv : ℝ) = 17 / 80 := rfl
  rw [hy]
  linarith

/-- The number `1 + ν⁺y₀` is positive. -/
theorem a_pos' (ν : ℝ) (hν : 0 ≤ ν) : (0 : ℝ) < 1 + ν * yv := by
  have hy : (yv : ℝ) = 17 / 80 := rfl
  rw [hy]
  linarith

/-- The bound of `Z₂(y₀)`. -/
theorem p_le (ν t s : ℝ) (hν2 : ν ≤ 2) (hts : t ≤ s) (hw : 0 < ww ν s yv) :
    z2 ν t yv ≤ pU ν s := by
  obtain ⟨h1, -, -, -, -, -, h7, -, -, -⟩ := signs
  exact mul_le_mul_of_nonneg_left
    (k2_anti _ _ _ (a_pos ν hν2) hw (ww_anti ν t s _ h1.le hts)) h7.le

/-- The bound of `-Z₂(-y₀)`. -/
theorem m_le (ν t s : ℝ) (hν : 0 ≤ ν) (hts : t ≤ s) (hw' : 0 < ww ν s (-yv)) :
    -z2 ν t (-yv) ≤ mU ν s := by
  obtain ⟨-, h2, -, -, -, -, -, h8, -, -⟩ := signs
  have h := mul_le_mul_of_nonneg_left
    (k2_anti _ _ _ (a_pos' ν hν) hw' (ww_anti ν t s _ h2.le hts)) (neg_nonneg.2 h8.le)
  have e : 1 - ν * -yv = 1 + ν * yv := by ring
  unfold z2 mU
  rw [e, ← neg_mul]
  exact h

/-- The bound of `𝔥[Z₁]`. -/
theorem h1_le (ν t s : ℝ) (hν : 0 ≤ ν) (hν2 : ν ≤ 2) (h0 : 0 ≤ t) (hts : t ≤ s)
    (hw : 0 < ww ν s yv) (hw' : 0 < ww ν s (-yv)) :
    hC (nP yv * b1 yv * k1 (1 - ν * yv) (ww ν t yv))
      (nP (-yv) * b1 (-yv) * k1 (1 - ν * -yv) (ww ν t (-yv))) ≤ h1U ν s := by
  obtain ⟨h1, h2, -, -, h5, h6, -, -, -, -⟩ := signs
  have hy : (0 : ℝ) < 2 * yv := by norm_num [yv]
  have e : 1 - ν * -yv = 1 + ν * yv := by ring
  have hp := mul_le_mul_of_nonneg_left
    (k1_anti _ _ _ (a_pos ν hν2) hw (ww_anti ν t s _ h1.le hts)) (mul_pos h5 h1).le
  have hm := mul_le_mul_of_nonneg_left
    (k1_anti _ _ _ (a_pos' ν hν) hw' (ww_anti ν t s _ h2.le hts))
    (mul_pos (neg_pos.2 h6) h2).le
  unfold hC h1U
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hy.le
  linarith

/-- The bound of `𝔥[Z₂]`. -/
theorem h2_le (ν t s : ℝ) (hν : 0 ≤ ν) (hν2 : ν ≤ 2) (h0 : 0 ≤ t) (hts : t ≤ s)
    (hw : 0 < ww ν s yv) (hw' : 0 < ww ν s (-yv)) :
    hC (z2 ν t yv) (z2 ν t (-yv)) ≤ h2U ν s := by
  have hy : (0 : ℝ) < 2 * yv := by norm_num [yv]
  have hp := p_le ν t s hν2 hts hw
  have hm := m_le ν t s hν hts hw'
  unfold hC h2U
  refine div_le_div_of_nonneg_right ?_ hy.le
  linarith

/-- The bound of `𝔴[Z₂]`. -/
theorem w2_le (ν r t s : ℝ) (hν : 0 ≤ ν) (hν2 : ν ≤ 2) (h0 : 0 ≤ r) (hrt : r ≤ t) (hts : t ≤ s)
    (hw : 0 < ww ν s yv) (hw' : 0 < ww ν s (-yv)) (hd : 0 ≤ ν + s * b1d (-yv)) :
    wC (z2 ν t yv) (z2 ν t (-yv)) (z2d ν t yv) (z2d ν t (-yv)) ≤ w2U ν r s := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9, h10⟩ := signs
  have hy : (0 : ℝ) < yv ^ 3 := by norm_num [yv]
  have hy1 : (0 : ℝ) ≤ yv / 2 + 1 / 4 := by norm_num [yv]
  have hy2 : (0 : ℝ) ≤ 1 / 4 - yv / 2 := by norm_num [yv]
  have ht : 0 ≤ t := h0.trans hrt
  have e : 1 - ν * -yv = 1 + ν * yv := by ring
  have hp := p_le ν t s hν2 hts hw
  have hm := m_le ν t s hν hts hw'
  have hdp : z2d ν t yv ≤ dpU ν s := by
    have hww := ww_anti ν t s _ h1.le hts
    have hd1 : 0 ≤ ν + t * b1d yv := add_nonneg hν (mul_nonneg ht h3.le)
    have hd2 : ν + t * b1d yv ≤ ν + s * b1d yv := by
      have := mul_le_mul_of_nonneg_right hts h3.le
      linarith
    exact add_le_add
      (mul_le_mul_of_nonneg_left (k2_anti _ _ _ (a_pos ν hν2) hw hww) h9.le)
      (mul_le_mul_of_nonneg_left (k2d_mono ν _ _ _ _ _ hν (a_pos ν hν2) hw hww hd1 hd2) h7.le)
  have hdm : -z2d ν t (-yv) ≤ dmU ν r s := by
    have hww := ww_anti ν t s _ h2.le hts
    have hwr := ww_anti ν r t _ h2.le hrt
    have hwt : 0 < ww ν t (-yv) := hw'.trans_le hww
    have hd1 : 0 ≤ ν + t * b1d (-yv) := by
      have := mul_le_mul_of_nonpos_right hts h4.le
      linarith
    have hd2 : ν + t * b1d (-yv) ≤ ν + r * b1d (-yv) := by
      have := mul_le_mul_of_nonpos_right hrt h4.le
      linarith
    have hA := mul_le_mul_of_nonneg_left (k2_anti _ _ _ (a_pos' ν hν) hwt hwr) h10.le
    have hB := mul_le_mul_of_nonneg_left
      (k2d_mono ν _ _ _ _ _ hν (a_pos' ν hν) hw' hww hd1 hd2) (neg_nonneg.2 h8.le)
    unfold z2d dmU
    rw [e]
    linarith
  have key : wC (z2 ν t yv) (z2 ν t (-yv)) (z2d ν t yv) (z2d ν t (-yv)) =
      ((yv / 2 + 1 / 4) * z2d ν t yv + (1 / 4 - yv / 2) * -z2d ν t (-yv) +
        7 / 6 * (z2 ν t yv + -z2 ν t (-yv))) / yv ^ 3 := by
    unfold wC
    field_simp
    ring
  rw [key]
  unfold w2U
  refine div_le_div_of_nonneg_right ?_ hy.le
  have hA := mul_le_mul_of_nonneg_left hdp hy1
  have hB := mul_le_mul_of_nonneg_left hdm hy2
  linarith

end Robinson.Cells
