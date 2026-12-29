/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Proofs.Cells.Check
public import Robinson.Proofs.Cells.Derivatives
public import Robinson.Proofs.Cells.Bounds
public import Robinson.Proofs.Cells.Rational

/-!
# Lemma 4.8

The inequalities between rational numbers imply Lemma 4.8 on each of the 256 cells.
-/

@[expose] public section

namespace Robinson.Cells

/-- The quadratic polynomial in `ϰ` is positive for every `ϰ ≥ 0`, if it is so with a smaller number
`d` in the place of `δ`. -/
theorem quad_pos (hi m d δ e : ℝ) (he : 0 ≤ e) (hd : 0 < d) (hdδ : d ≤ δ)
    (h : (0 ≤ d ^ 2 - 130 * hi ∧ 0 ≤ 2 * (293 / 540) * d - hi * m) ∨
      (0 < d ^ 2 - 130 * hi ∧
        (2 * (293 / 540) * d - hi * m) ^ 2 < 4 * (d ^ 2 - 130 * hi) * (293 / 540) ^ 2)) :
    0 < (293 / 540 + δ * e) ^ 2 - hi * e * (m + 130 * e) := by
  have hδ : 0 < δ := hd.trans_le hdδ
  have hle : d * e ≤ δ * e := mul_le_mul_of_nonneg_right hdδ he
  have hde : 0 ≤ d * e := mul_nonneg hd.le he
  have h1 : (293 / 540 + d * e) ^ 2 ≤ (293 / 540 + δ * e) ^ 2 := by
    apply pow_le_pow_left₀ <;> linarith
  suffices h2 : 0 < (293 / 540 + d * e) ^ 2 - hi * e * (m + 130 * e) by linarith
  have e1 : (293 / 540 + d * e) ^ 2 - hi * e * (m + 130 * e) =
      (d ^ 2 - 130 * hi) * e ^ 2 + (2 * (293 / 540) * d - hi * m) * e + (293 / 540) ^ 2 := by ring
  rw [e1]
  generalize d ^ 2 - 130 * hi = A at h ⊢
  generalize 2 * (293 / 540) * d - hi * m = B at h ⊢
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have := mul_nonneg hA (sq_nonneg e)
    have := mul_nonneg hB he
    norm_num
    linarith
  · by_contra hneg
    have h3 := mul_nonpos_of_nonneg_of_nonpos hA.le (not_lt.1 hneg)
    nlinarith [sq_nonneg (2 * A * e + B)]

/-- `ν⁺` lies between `0` and `2`. -/
theorem nu_bounds (lo : ℝ) (h0 : 0 ≤ lo) : 0 ≤ nuC lo ∧ nuC lo ≤ 2 :=
  ⟨le_max_of_le_left (by norm_num), max_le (by norm_num) (by linarith)⟩

/-- `T⁺` is not negative. -/
theorem tT_nonneg (ν : ℝ) (h0 : 0 ≤ ν) (h2 : ν ≤ 2) : 0 ≤ tT ν := by
  have hv : 0 ≤ vV ν := by unfold vV; positivity
  have hv2 : vV ν ≤ 80 / 3 := by
    have h3 : ν ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h0 h2 3
    have h4 : ν ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h0 h2 4
    unfold vV
    linarith
  have hy : (yv : ℝ) = 17 / 80 := rfl
  unfold tT
  refine div_nonneg (by positivity) ?_
  rw [hy]
  norm_num
  linarith

/-- The number `Λ` of the paper is at most its rational bound, and `Π₋` is positive. -/
theorem lam_le (lo hi r s n : ℝ) (h0 : 0 ≤ lo)
    (h : Good lo hi (nuC lo) (etaPlus lo hi) r s n) :
    0 < PiLow lo hi ∧ Lam lo hi ≤ numU (nuC lo) r s n / piL (nuC lo) s := by
  obtain ⟨hν, hν2⟩ := nu_bounds lo h0
  obtain ⟨hr, hrs, hs, hss, hw, hw', hd, hn, hnn, hnum, hh1, hpi0, -, -⟩ := h
  set ν := nuC lo with hνdef
  set η := etaPlus lo hi with hη
  have hrt : r ≤ Real.sqrt η := Real.le_sqrt_of_sq_le hrs
  have hts : Real.sqrt η ≤ s := Real.sqrt_le_iff.2 ⟨hs, hss⟩
  have ht : 0 ≤ Real.sqrt η := Real.sqrt_nonneg η
  obtain ⟨b1p, b1m, -⟩ := signs
  have hwt : 0 < ww ν (Real.sqrt η) yv := hw.trans_le (ww_anti ν _ s _ b1p.le hts)
  have hwt' : 0 < ww ν (Real.sqrt η) (-yv) := hw'.trans_le (ww_anti ν _ s _ b1m.le hts)
  have hH1 : frakH (Z1Of ν η) ≤ h1U ν s := by
    rw [frakH_eq, z1_eq, z1_eq]
    exact h1_le ν _ s hν hν2 ht hts hw hw'
  have hH2 : frakH (Z2Of ν η) ≤ h2U ν s := by
    rw [frakH_eq, z2_eq, z2_eq]
    exact h2_le ν _ s hν hν2 ht hts hw hw'
  have hy : (yv : ℝ) = 17 / 80 := rfl
  have hW2 : frakW (Z2Of ν η) ≤ w2U ν r s := by
    rw [frakW_eq _ _ _
      (z2_hasDerivAt ν η yv (by norm_num [hy]) (by norm_num [hy]) (a_pos ν hν2).ne' hwt.ne')
      (z2_hasDerivAt ν η (-yv) (by norm_num [hy]) (by norm_num [hy])
        (by have := a_pos' ν hν; rw [mul_neg, sub_neg_eq_add]; exact this.ne') hwt'.ne'),
      z2_eq, z2_eq]
    exact w2_le ν r _ s hν hν2 hr hrt hts hw hw' hd
  have hT : TPlusOf ν = tT ν := rfl
  have hT0 : 0 ≤ tT ν := tT_nonneg ν hν hν2
  have hpi : piL ν s ≤ PiLow lo hi := by
    have h3 : Real.sqrt η * frakH (Z1Of ν η) ≤ s * h1U ν s :=
      (mul_le_mul_of_nonneg_left hH1 ht).trans (mul_le_mul_of_nonneg_right hts hh1)
    exact sub_le_sub_left h3 _
  have hPi : 0 < PiLow lo hi := hpi0.trans_le hpi
  have hnp : nPlus lo ≤ n := by
    refine Real.sqrt_le_iff.2 ⟨hn, ?_⟩
    have e : Mcap lo + 130 * ePlus lo = 20 + n6 ν ^ 2 + 130 * (4 * (1 - lo)) := by
      unfold Mcap N6 ePlus
      rw [show nuPlus lo = ν from rfl, n6_eq ν hν hν2]
    rw [e]
    exact hnn
  have hnp0 : 0 ≤ nPlus lo := Real.sqrt_nonneg _
  refine ⟨hPi, ?_⟩
  have hnumle : frakW (Z2Of ν η) + TPlusOf ν * frakH (Z2Of ν η) + nPlus lo * frakH (Z1Of ν η) ≤
      numU ν r s n := by
    have h4 := mul_le_mul_of_nonneg_left hH2 hT0
    have h5 := (mul_le_mul_of_nonneg_left hH1 hnp0).trans (mul_le_mul_of_nonneg_right hnp hh1)
    unfold numU
    rw [hT]
    linarith
  calc Lam lo hi = (frakW (Z2Of ν η) + TPlusOf ν * frakH (Z2Of ν η) +
        nPlus lo * frakH (Z1Of ν η)) / PiLow lo hi := rfl
    _ ≤ numU ν r s n / PiLow lo hi := div_le_div_of_nonneg_right hnumle hPi.le
    _ ≤ numU ν r s n / piL ν s := div_le_div_of_nonneg_left hnum hpi0 hpi

/-- Lemma 4.8 on one cell. -/
theorem cell_of_good (lo hi r s n : ℝ) (h0 : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h : Good lo hi (nuC lo) (etaPlus lo hi) r s n) :
    (0 < fa lo y0 ∧ 0 < fa lo (-y0) ∧ 0 < fd lo hi y0 ∧ 0 < fd lo hi (-y0)) ∧ 0 < PiLow lo hi ∧
      ∀ e : ℝ, 0 ≤ e → e ≤ ePlus lo → 0 < 293 / 540 + dcap lo hi * e ∧
        0 < (293 / 540 + dcap lo hi * e) ^ 2 - hi * e * (Mcap lo + 130 * e) := by
  obtain ⟨hν, hν2⟩ := nu_bounds lo h0
  obtain ⟨hPi, hLam⟩ := lam_le lo hi r s n h0 h
  have hts : Real.sqrt (etaPlus lo hi) ≤ s := Real.sqrt_le_iff.2 ⟨h.s_nonneg, h.s_sq⟩
  obtain ⟨b1p, b1m, -⟩ := signs
  have hf : 0 < fa lo y0 := a_pos (nuC lo) hν2
  have hf' : 0 < fa lo (-y0) := by
    have h2 := a_pos' (nuC lo) hν
    have e : fa lo (-y0) = 1 + nuC lo * yv := by
      change 1 - nuC lo * -yv = _
      ring
    rwa [e]
  have hg : 0 < fd lo hi y0 := h.w_pos.trans_le (ww_anti (nuC lo) _ s _ b1p.le hts)
  have hg' : 0 < fd lo hi (-y0) := h.w_pos'.trans_le (ww_anti (nuC lo) _ s _ b1m.le hts)
  refine ⟨⟨hf, hf', hg, hg'⟩, hPi, fun e he _ => ?_⟩
  have hdle : dL lo hi (nuC lo) r s n ≤ dcap lo hi := by
    have h2 := mul_le_mul_of_nonneg_left hLam hhi
    unfold dL dcap
    rw [y0_eq]
    linarith
  have hd := h.dL_pos
  have hdc := mul_nonneg (hd.trans_le hdle).le he
  refine ⟨by linarith, ?_⟩
  have e1 : Mcap lo = 20 + n6 (nuC lo) ^ 2 := by
    unfold Mcap N6
    rw [show nuPlus lo = nuC lo from rfl, n6_eq _ hν hν2]
  rw [e1]
  exact quad_pos hi _ _ _ e he hd hdle h.quad

/-- **Lemma 4.8** of the paper. -/
theorem lemma_4_8 : CellInequalities := by
  intro i hi
  have hi' : i < 256 := by omega
  have h := good_cast _ _ _ _ _ _ _ (cells_good i hi')
  rw [nuC_cast, etaC_cast] at h
  have e1 : (((i : ℚ) / 256 : ℚ) : ℝ) = (i : ℝ) / 256 := by push_cast; rfl
  have e2 : ((((i : ℚ) + 1) / 256 : ℚ) : ℝ) = ((i : ℝ) + 1) / 256 := by push_cast; rfl
  rw [e1, e2, ← etaPlus_eq i hi'] at h
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact cell_of_good _ _ _ _ _ (by positivity) (by positivity) h

end Robinson.Cells
