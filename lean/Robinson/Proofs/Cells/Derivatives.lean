/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Proofs.Cells.Formulas

/-!
# Lemma 4.8: the functions of the paper and their derivatives in closed form
-/

@[expose] public section

namespace Robinson.Cells

/-- The number `y₀` of the paper is `17/80`. -/
theorem y0_eq : y0 = (yv : ℝ) := rfl

/-- `𝔥[Z]` depends on the values of `Z` at `±y₀` only. -/
theorem frakH_eq (Z : ℝ → ℝ) : frakH Z = hC (Z yv) (Z (-yv)) := by
  unfold frakH oddPart hC
  rw [y0_eq]
  field_simp

/-- `𝔴[Z]` depends on the values of `Z` and of its derivative at `±y₀` only. -/
theorem frakW_eq (Z : ℝ → ℝ) (dp dm : ℝ) (hp : HasDerivAt Z dp yv) (hm : HasDerivAt Z dm (-yv)) :
    frakW Z = wC (Z yv) (Z (-yv)) dp dm := by
  have hm' : HasDerivAt (fun x => Z (-x)) (-dm) yv := by
    have h := HasDerivAt.comp (yv : ℝ) hm (hasDerivAt_neg (yv : ℝ))
    simpa [Function.comp_def] using h
  have h1 : HasDerivAt (oddPart Z) ((dp - -dm) / 2) yv := (hp.sub hm').div_const 2
  have h2 : HasDerivAt (evenPart Z) ((dp + -dm) / 2) yv := (hp.add hm').div_const 2
  unfold frakW
  rw [y0_eq, h1.deriv, h2.deriv]
  unfold wC oddPart
  ring

/-- The function `Z₆` in closed form. -/
theorem z6_eq (ν x : ℝ) : Z6Of ν x = z6 ν x := by
  rfl

/-- The derivative of `Z₆`. -/
theorem z6_hasDerivAt (ν x : ℝ) (h1 : 1 - 2 / 3 * x ≠ 0) (h2 : 1 - 2 * x ≠ 0) (h3 : 1 - ν * x ≠ 0) :
    HasDerivAt (Z6Of ν) (z6d ν x) x := by
  have hu : HasDerivAt (fun y : ℝ => 1 - 2 / 3 * y) (-(2 / 3)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 / 3 : ℝ)).const_sub 1
  have hv : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub 1
  have ha : HasDerivAt (fun y : ℝ => 1 - ν * y) (-ν) x := by
    simpa using ((hasDerivAt_id x).const_mul ν).const_sub 1
  have h := (((hasDerivAt_id x).pow 7).div (((hu.pow 3).mul hv).mul (ha.pow 3))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h1) h2) (pow_ne_zero 3 h3))).const_mul
      (20 / 33 * (4 / 3) ^ 6 : ℝ)
  refine h.congr_deriv ?_
  simp only [z6d, id, Pi.mul_apply, Pi.pow_apply]
  generalize 1 - 2 / 3 * x = u at h1 ⊢
  generalize 1 - 2 * x = v at h2 ⊢
  generalize 1 - ν * x = a at h3 ⊢
  field_simp
  ring

/-- The function `Z₁` in closed form. -/
theorem z1_eq (ν η x : ℝ) :
    Z1Of ν η x = nP x * b1 x * k1 (1 - ν * x) (ww ν (Real.sqrt η) x) := by
  have h : fdOf ν η x = ww ν (Real.sqrt η) x := rfl
  unfold Z1Of
  rw [h]
  rfl

/-- The function `Z₂` in closed form. -/
theorem z2_eq (ν η x : ℝ) : Z2Of ν η x = z2 ν (Real.sqrt η) x := by
  have h : fdOf ν η x = ww ν (Real.sqrt η) x := rfl
  unfold Z2Of
  rw [h]
  rfl

/-- The derivative of `B₁`. -/
private theorem b1_hasDerivAt (x : ℝ) (h2 : 1 - 2 * x ≠ 0) : HasDerivAt b1 (b1d x) x := by
  have hv : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub 1
  have h := (((hasDerivAt_id x).pow 2).div hv h2).const_mul (16 / 15 : ℝ)
  refine h.congr_deriv ?_
  simp only [b1d, id, Pi.pow_apply]
  field_simp
  ring

/-- The derivative of `N₊ B₂`. -/
private theorem gg_hasDerivAt (x : ℝ) (h1 : 1 - 2 / 3 * x ≠ 0) (h2 : 1 - 2 * x ≠ 0) :
    HasDerivAt gg (ggd x) x := by
  have hu : HasDerivAt (fun y : ℝ => 1 - 2 / 3 * y) (-(2 / 3)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 / 3 : ℝ)).const_sub 1
  have hv : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub 1
  have hn : HasDerivAt nP (1 + 4 / 3 * x) x := by
    have h := (hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul (2 / 3 : ℝ)).const_add 1)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hb : HasDerivAt b2 (b2d x) x := by
    have h := ((((hasDerivAt_id x).pow 4).div (hu.pow 2) (pow_ne_zero 2 h1)).const_mul
      (256 / 243 : ℝ)).add ((((hasDerivAt_id x).pow 5).div ((hu.pow 2).mul hv)
        (mul_ne_zero (pow_ne_zero 2 h1) h2)).const_mul (4096 / 3645 : ℝ))
    refine h.congr_deriv ?_
    simp only [b2d, id, Pi.mul_apply, Pi.pow_apply]
    generalize 1 - 2 / 3 * x = u at h1 ⊢
    generalize 1 - 2 * x = v at h2 ⊢
    field_simp
    ring
  exact hn.mul hb

/-- The derivative of `𝒴`. -/
private theorem ww_hasDerivAt (ν t x : ℝ) (h2 : 1 - 2 * x ≠ 0) :
    HasDerivAt (fun y => ww ν t y) (-(ν + t * b1d x)) x := by
  have ha : HasDerivAt (fun y : ℝ => 1 - ν * y) (-ν) x := by
    simpa using ((hasDerivAt_id x).const_mul ν).const_sub 1
  refine (ha.sub ((b1_hasDerivAt x h2).const_mul t)).congr_deriv ?_
  ring

/-- The derivative of the bracket of `Z₂`. -/
private theorem k2_hasDerivAt (ν d x : ℝ) (a w : ℝ → ℝ) (ha : HasDerivAt a (-ν) x)
    (hw : HasDerivAt w (-d) x) (h3 : a x ≠ 0) (h4 : w x ≠ 0) :
    HasDerivAt (fun y => k2 (a y) (w y)) (k2d ν (a x) (w x) d) x := by
  have h := ((hasDerivAt_const x (2 : ℝ)).div ((ha.pow 3).mul hw)
    (mul_ne_zero (pow_ne_zero 3 h3) h4)).add ((hasDerivAt_const x (1 : ℝ)).div
      ((ha.pow 2).mul (hw.pow 2)) (mul_ne_zero (pow_ne_zero 2 h3) (pow_ne_zero 2 h4)))
  refine h.congr_deriv ?_
  simp only [k2d, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

/-- The derivative of `Z₂`. -/
theorem z2_hasDerivAt (ν η x : ℝ) (h1 : 1 - 2 / 3 * x ≠ 0) (h2 : 1 - 2 * x ≠ 0) (h3 : 1 - ν * x ≠ 0)
    (h4 : ww ν (Real.sqrt η) x ≠ 0) : HasDerivAt (Z2Of ν η) (z2d ν (Real.sqrt η) x) x := by
  have he : Z2Of ν η = fun y => gg y * k2 (1 - ν * y) (ww ν (Real.sqrt η) y) :=
    funext fun y => z2_eq ν η y
  have ha : HasDerivAt (fun y : ℝ => 1 - ν * y) (-ν) x := by
    simpa using ((hasDerivAt_id x).const_mul ν).const_sub 1
  rw [he]
  exact (gg_hasDerivAt x h1 h2).mul
    (k2_hasDerivAt ν _ x _ _ ha (ww_hasDerivAt ν _ x h2) h3 h4)

/-- The number `N₆` in closed form. -/
theorem n6_eq (ν : ℝ) (h0 : 0 ≤ ν) (h2 : ν ≤ 2) : N6Of ν = n6 ν := by
  have hy : (yv : ℝ) = 17 / 80 := rfl
  have hp := z6_hasDerivAt ν yv (by norm_num [hy]) (by norm_num [hy]) (by rw [hy]; nlinarith)
  have hm := z6_hasDerivAt ν (-yv) (by norm_num [hy]) (by norm_num [hy]) (by rw [hy]; nlinarith)
  unfold N6Of
  rw [frakW_eq _ _ _ hp hm, frakH_eq]
  rfl

end Robinson.Cells
