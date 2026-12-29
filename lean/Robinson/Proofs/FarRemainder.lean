/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Far

/-!
# Lemma 6.4: the bound for the remainder

The proof follows the one of another mathematician (private communication, 2026).
-/

@[expose] public section

namespace Robinson.Proofs

private lemma far_u_bounds (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 383 / 1000) :
    0 ≤ 2 * c ^ 2 ∧ 2 * c ^ 2 ≤ (3 / 10 : ℝ) := by
  constructor
  · positivity
  · have hp : 0 ≤ c * ((383 / 1000 : ℝ) - c) :=
      mul_nonneg h0 (sub_nonneg.mpr h1)
    nlinarith

/-- `A_R` as a rational function of `u = 2c²`. -/
theorem far_A_closed (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 383 / 1000) :
    A0 c = -(4 * (25 - 12 * (2 * c ^ 2) + 2 * (2 * c ^ 2) ^ 2)) / (25 - 8 * (2 * c ^ 2)) ^ 2 := by
  have hu := far_u_bounds c h0 h1
  have hc : 0 ≤ 1 - c ^ 2 := by
    nlinarith [hu.2]
  have hs : (Real.sqrt (1 - c ^ 2)) ^ 2 = 1 - c ^ 2 :=
    Real.sq_sqrt hc
  have hcs :
      (c * Real.sqrt (1 - c ^ 2)) ^ 2 = c ^ 2 * (1 - c ^ 2) := by
    rw [mul_pow, hs]
  let z : ℂ := 1 + (xfar : ℂ) * emeps c
  have hzre : z.re = (5 - 2 * c ^ 2) / 4 := by
    norm_num [z, xfar, emeps, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have hzim : z.im = -(c * Real.sqrt (1 - c ^ 2)) / 2 := by
    norm_num [z, xfar, emeps, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have hznorm : Complex.normSq z = (25 - 16 * c ^ 2) / 16 := by
    rw [Complex.normSq_apply, hzre, hzim]
    nlinarith [hcs]
  have hz2re :
      (z ^ 2).re = (25 - 24 * c ^ 2 + 8 * c ^ 4) / 16 := by
    rw [pow_two, Complex.mul_re, hzre, hzim]
    nlinarith [hcs]
  have hz2norm :
      Complex.normSq (z ^ 2) = ((25 - 16 * c ^ 2) / 16) ^ 2 := by
    rw [map_pow, hznorm]
  have hd : 25 - 16 * c ^ 2 ≠ 0 := by
    nlinarith [hu.2]
  have hd' : 25 - 8 * (2 * c ^ 2) ≠ 0 := by
    nlinarith [hu.2]
  change (-(xfar : ℂ) / z ^ 2).re = _
  rw [Complex.div_re, hz2re, hz2norm]
  norm_num [xfar] <;> field_simp [hd, hd'] <;> ring

/-- `A(0) - A(u) ≤ u/30` with `A(0) = -4/25` and `u = 2c²`. -/
theorem far_A_bound (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 383 / 1000) :
    -(4 / 25) - A0 c ≤ 2 * c ^ 2 / 30 := by
  let u : ℝ := 2 * c ^ 2
  have hu : 0 ≤ u ∧ u ≤ (3 / 10 : ℝ) := far_u_bounds c h0 h1
  have hp : 0 < 25 - 8 * u := by
    linarith [hu.2]
  have hpoly : 0 ≤ 3625 - 8320 * u + 1600 * u ^ 2 := by
    nlinarith [sq_nonneg u, hu.2]
  have hrat :
      (4 * (25 - 12 * u + 2 * u ^ 2)) / (25 - 8 * u) ^ 2 ≤
        4 / 25 + u / 30 := by
    apply (div_le_iff₀ (sq_pos_of_pos hp)).2
    nlinarith [mul_nonneg hu.1 hpoly]
  rw [far_A_closed c h0 h1]
  change
    -(4 / 25 : ℝ) -
        (-(4 * (25 - 12 * u + 2 * u ^ 2)) / (25 - 8 * u) ^ 2) ≤
      u / 30
  rw [neg_div]
  linarith only [hrat]

/-- The real derivative of the logarithmic primitive used in the estimates for `B0`. -/
private lemma far_log_primitive_hasDerivAt
    (e : ℂ) (he : e ≠ 0) (t : ℝ)
    (ht : 0 < (1 + (t : ℂ) * e).re) :
    HasDerivAt
      (fun s : ℝ => (e⁻¹ * Complex.log (1 + (s : ℂ) * e)).re)
      ((1 + (t : ℂ) * e)⁻¹).re t := by
  have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have ha : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * e) e t := by
    simpa using (hid.mul_const e).const_add 1
  have hlog :
      HasDerivAt
        (fun s : ℝ => e⁻¹ * Complex.log (1 + (s : ℂ) * e))
        (e⁻¹ * (e / (1 + (t : ℂ) * e))) t :=
    HasDerivAt.const_mul e⁻¹
      (ha.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl ht)))
  have hreal :
      HasDerivAt
        (fun s : ℝ => (e⁻¹ * Complex.log (1 + (s : ℂ) * e)).re)
        (e⁻¹ * (e / (1 + (t : ℂ) * e))).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hcancel :
      e⁻¹ * (e / (1 + (t : ℂ) * e)) =
        (1 + (t : ℂ) * e)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ he, one_mul]
  simpa only [hcancel] using hreal

/-- A polynomial lower comparison for the logarithmic derivative. -/
private lemma far_log_derivative_nonneg
    (u t : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 3 / 10)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    0 ≤
      (1 + t * (1 - u)) / ((1 + t) ^ 2 - 2 * t * u) -
        1 / (1 + t) - u * (t - 4 * t ^ 2 + 5 * t ^ 3) := by
  have ha : 0 < 1 + t := by
    linarith
  have hunit : 0 ≤ 1 - u := by
    linarith
  have hd : 0 < (1 + t) ^ 2 - 2 * t * u := by
    nlinarith [sq_nonneg t, mul_nonneg ht0 hunit]
  have hdle : (1 + t) ^ 2 - 2 * t * u ≤ (1 + t) ^ 2 := by
    nlinarith only [mul_nonneg ht0 hu0]
  have hnum : 0 ≤ u * t * (1 - t) :=
    mul_nonneg (mul_nonneg hu0 ht0) (by linarith)
  have ht2 : t ^ 2 ≤ (1 / 16 : ℝ) := by
    have hp := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    nlinarith only [hp, ht1]
  have ht3 : t ^ 3 ≤ (1 / 64 : ℝ) := by
    have hp := mul_le_mul_of_nonneg_left ht2 ht0
    nlinarith only [hp, ht1]
  have hpol : 0 ≤ 4 - 4 * t - 11 * t ^ 2 - 5 * t ^ 3 := by
    nlinarith only [ht1, ht2, ht3]
  have hpoly :
      (1 - 4 * t + 5 * t ^ 2) * (1 + t) ^ 3 ≤ 1 - t := by
    nlinarith only [mul_nonneg (sq_nonneg t) hpol]
  have hlower :
      u * (t - 4 * t ^ 2 + 5 * t ^ 3) ≤
        u * t * (1 - t) / (1 + t) ^ 3 := by
    apply (le_div_iff₀ (pow_pos ha 3)).2
    have hp := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hu0 ht0)
    nlinarith only [hp]
  have hden :
      (1 + t) * ((1 + t) ^ 2 - 2 * t * u) ≤ (1 + t) ^ 3 := by
    calc
      (1 + t) * ((1 + t) ^ 2 - 2 * t * u) ≤
          (1 + t) * (1 + t) ^ 2 :=
        mul_le_mul_of_nonneg_left hdle ha.le
      _ = (1 + t) ^ 3 := by ring
  have hratio :
      u * t * (1 - t) / (1 + t) ^ 3 ≤
        u * t * (1 - t) /
          ((1 + t) * ((1 + t) ^ 2 - 2 * t * u)) := by
    apply (div_le_div_iff₀ (pow_pos ha 3) (mul_pos ha hd)).2
    exact mul_le_mul_of_nonneg_left hden hnum
  have heq :
      (1 + t * (1 - u)) / ((1 + t) ^ 2 - 2 * t * u) -
          1 / (1 + t) =
        u * t * (1 - t) /
          ((1 + t) * ((1 + t) ^ 2 - 2 * t * u)) := by
    apply (eq_div_iff (mul_ne_zero (ne_of_gt ha) (ne_of_gt hd))).2
    calc
      ((1 + t * (1 - u)) / ((1 + t) ^ 2 - 2 * t * u) -
          1 / (1 + t)) *
          ((1 + t) * ((1 + t) ^ 2 - 2 * t * u)) =
        (((1 + t * (1 - u)) / ((1 + t) ^ 2 - 2 * t * u)) *
            ((1 + t) ^ 2 - 2 * t * u)) * (1 + t) -
          ((1 / (1 + t)) * (1 + t)) *
            ((1 + t) ^ 2 - 2 * t * u) := by ring
      _ = u * t * (1 - t) := by
        rw [div_mul_cancel₀ _ (ne_of_gt hd),
          div_mul_cancel₀ _ (ne_of_gt ha)]
        ring
  linarith only [heq, hratio, hlower]

/-- `B(0) - B(u) ≥ 3u/200` with `B(0) = -log(5/4)` and `u = 2c²`. -/
theorem far_B_bound (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 383 / 1000) :
    3 * (2 * c ^ 2) / 200 ≤ -Real.log (5 / 4) - B0 c := by
  let u : ℝ := 2 * c ^ 2
  have hu : 0 ≤ u ∧ u ≤ (3 / 10 : ℝ) := far_u_bounds c h0 h1
  have hc : 0 ≤ 1 - c ^ 2 := by
    dsimp only [u] at hu
    nlinarith [hu.2]
  have hs : (Real.sqrt (1 - c ^ 2)) ^ 2 = 1 - c ^ 2 :=
    Real.sq_sqrt hc
  have hcs :
      (c * Real.sqrt (1 - c ^ 2)) ^ 2 = c ^ 2 * (1 - c ^ 2) := by
    rw [mul_pow, hs]
  have hre : (emeps c).re = 1 - u := by
    dsimp only [u]
    norm_num [emeps, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have him : (emeps c).im = -2 * (c * Real.sqrt (1 - c ^ 2)) := by
    norm_num [emeps, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have he : emeps c ≠ 0 := by
    intro hz
    have hzero : (emeps c).re = 0 := by
      rw [hz]
      rfl
    rw [hre] at hzero
    linarith [hu.2]
  have hzre (t : ℝ) :
      (1 + (t : ℂ) * emeps c).re = 1 + t * (1 - u) := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
  have hzim (t : ℝ) :
      (1 + (t : ℂ) * emeps c).im =
        t * (-2 * (c * Real.sqrt (1 - c ^ 2))) := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add, him]
  have hnorm (t : ℝ) :
      Complex.normSq (1 + (t : ℂ) * emeps c) =
        (1 + t) ^ 2 - 2 * t * u := by
    rw [Complex.normSq_apply, hzre, hzim]
    dsimp only [u]
    nlinarith [congrArg (fun r : ℝ => t ^ 2 * r) hcs]
  have hinv (t : ℝ) :
      ((1 + (t : ℂ) * emeps c)⁻¹).re =
        (1 + t * (1 - u)) / ((1 + t) ^ 2 - 2 * t * u) := by
    rw [← one_div, Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero]
    rw [hzre, hnorm]
    simp only [zero_div, add_zero]
  let F : ℝ → ℝ :=
    fun t => ((emeps c)⁻¹ * Complex.log (1 + (t : ℂ) * emeps c)).re
  let H : ℝ → ℝ :=
    fun t => t ^ 2 / 2 - (4 / 3) * t ^ 3 + (5 / 4) * t ^ 4
  let D : ℝ → ℝ :=
    fun t => F t - Real.log (1 + t) - u * H t
  have hF (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt F
        ((1 + t * (1 - u)) / ((1 + t) ^ 2 - 2 * t * u)) t := by
    have hzpos : 0 < (1 + (t : ℂ) * emeps c).re := by
      rw [hzre]
      have hp : 0 ≤ 1 - u := by
        linarith [hu.2]
      nlinarith [mul_nonneg ht hp]
    have hd := far_log_primitive_hasDerivAt (emeps c) he t hzpos
    rw [hinv] at hd
    exact hd
  have hH (t : ℝ) :
      HasDerivAt H (t - 4 * t ^ 2 + 5 * t ^ 3) t := by
    have h2 := ((hasDerivAt_id t).pow 2).div_const (2 : ℝ)
    have h3 := ((hasDerivAt_id t).pow 3).const_mul (4 / 3 : ℝ)
    have h4 := ((hasDerivAt_id t).pow 4).const_mul (5 / 4 : ℝ)
    have hd :
        HasDerivAt H
          ((2 : ℝ) * t ^ (2 - 1) * 1 / 2 -
            (4 / 3 : ℝ) * (3 * t ^ (3 - 1) * 1) +
            (5 / 4 : ℝ) * (4 * t ^ (4 - 1) * 1)) t :=
      (h2.sub h3).add h4
    have hcoeff :
        (2 : ℝ) * t ^ (2 - 1) * 1 / 2 -
            (4 / 3 : ℝ) * (3 * t ^ (3 - 1) * 1) +
            (5 / 4 : ℝ) * (4 * t ^ (4 - 1) * 1) =
          t - 4 * t ^ 2 + 5 * t ^ 3 := by
      norm_num <;> ring
    rw [hcoeff] at hd
    exact hd
  have hlog (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
    simpa using
      (((hasDerivAt_id t).const_add (1 : ℝ)).log
        (by linarith : (1 : ℝ) + t ≠ 0))
  have hD (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt D
        ((1 + t * (1 - u)) / ((1 + t) ^ 2 - 2 * t * u) -
          1 / (1 + t) - u * (t - 4 * t ^ 2 + 5 * t ^ 3)) t := by
    exact ((hF t ht).sub (hlog t ht)).sub ((hH t).const_mul u)
  have hm : MonotoneOn D (Set.Icc (0 : ℝ) (1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hD t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      exact (hD t (interior_subset ht).1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hD t (interior_subset ht).1).deriv]
      exact far_log_derivative_nonneg u t hu.1 hu.2
        (interior_subset ht).1 (interior_subset ht).2
  have hcomp : D 0 ≤ D (1 / 4) :=
    hm (by norm_num) (by norm_num) (by norm_num)
  have hD0 : D 0 = 0 := by
    simp [D, F, H]
  have hHq : H (1 / 4) = 47 / 3072 := by
    norm_num [H]
  have hB : B0 c = -F (1 / 4) := by
    dsimp only [B0, F, xfar]
    rw [neg_mul, Complex.neg_re]
  rw [hD0] at hcomp
  change
    0 ≤ F (1 / 4) - Real.log (1 + (1 / 4 : ℝ)) - u * H (1 / 4)
    at hcomp
  rw [hHq] at hcomp
  have harg : (1 : ℝ) + 1 / 4 = 5 / 4 := by
    norm_num
  rw [harg] at hcomp
  rw [hB]
  change 3 * u / 200 ≤ -Real.log (5 / 4) - -F (1 / 4)
  nlinarith only [hcomp, hu.1]

/-- The remaining logarithmic estimate needed for nonnegative factors. -/
private lemma far_B_lower (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 383 / 1000) :
    -V0 ≤ B0 c := by
  have hu := far_u_bounds c h0 h1
  have hre : (emeps c).re = 1 - 2 * c ^ 2 := by
    norm_num [emeps, pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  have hepos : 0 < (emeps c).re := by
    rw [hre]
    nlinarith [hu.2]
  have he : emeps c ≠ 0 := by
    intro hz
    have hzero : (emeps c).re = 0 := by
      rw [hz]
      rfl
    linarith
  let F : ℝ → ℝ :=
    fun t => ((emeps c)⁻¹ * Complex.log (1 + (t : ℂ) * emeps c)).re
  have hzre :
      ∀ t : ℝ, 0 ≤ t → 1 ≤ (1 + (t : ℂ) * emeps c).re := by
    intro t ht
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [mul_nonneg ht hepos.le]
  have hF :
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt F ((1 + (t : ℂ) * emeps c)⁻¹).re t := by
    intro t ht
    exact far_log_primitive_hasDerivAt (emeps c) he t
      (by linarith [hzre t ht])
  have hrec :
      ∀ t : ℝ, 0 ≤ t →
        ((1 + (t : ℂ) * emeps c)⁻¹).re ≤ 1 := by
    intro t ht
    let z : ℂ := 1 + (t : ℂ) * emeps c
    have hz : 1 ≤ z.re := hzre t ht
    have hn : z.re ≤ Complex.normSq z := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
    have hnpos : 0 < Complex.normSq z := by
      linarith
    have hreal : (z⁻¹).re = z.re / Complex.normSq z := by
      rw [← one_div, Complex.div_re]
      simp
    change (z⁻¹).re ≤ 1
    rw [hreal]
    exact (div_le_iff₀ hnpos).mpr (by simpa using hn)
  let G : ℝ → ℝ := fun t => t - F t
  have hG :
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt G (1 - ((1 + (t : ℂ) * emeps c)⁻¹).re) t := by
    intro t ht
    exact (hasDerivAt_id t).sub (hF t ht)
  have hm : MonotoneOn G (Set.Icc (0 : ℝ) (1 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hG t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      exact (hG t (interior_subset ht).1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hG t (interior_subset ht).1).deriv]
      exact sub_nonneg.mpr (hrec t (interior_subset ht).1)
  have hcomp : G 0 ≤ G (1 / 4) :=
    hm (by norm_num) (by norm_num) (by norm_num)
  have hF0 : F 0 = 0 := by
    simp [F]
  have hFq : F (1 / 4) ≤ 1 / 4 := by
    dsimp only [G] at hcomp
    rw [hF0] at hcomp
    linarith only [hcomp]
  have hB : B0 c = -F (1 / 4) := by
    dsimp only [B0, F, xfar]
    rw [neg_mul, Complex.neg_re]
  have hp : (2 : ℝ) ^ 2 ≤ (4 / 3 : ℝ) ^ 5 := by
    norm_num
  have hl :=
    Real.log_le_log (by norm_num : 0 < (2 : ℝ) ^ 2) hp
  have hlog :
      2 * Real.log (2 : ℝ) ≤ 5 * Real.log (4 / 3 : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using hl
  have hv : (1 / 4 : ℝ) ≤ V0 := by
    unfold V0
    nlinarith only [hlog, Real.log_two_gt_d9]
  rw [hB]
  linarith only [hFq, hv]

/-- The four factors under the roots are nonnegative. -/
theorem far_factors_nonneg (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 383 / 1000) :
    0 ≤ U0 + A0 c ∧ 0 ≤ V0 + B0 c ∧ 0 ≤ U0 - A0 c ∧ 0 ≤ V0 - B0 c := by
  let u : ℝ := 2 * c ^ 2
  have hu : 0 ≤ u ∧ u ≤ (3 / 10 : ℝ) := far_u_bounds c h0 h1
  have hn : 0 ≤ 25 - 12 * u + 2 * u ^ 2 := by
    nlinarith [sq_nonneg u, hu.2]
  have ha0 : A0 c ≤ 0 := by
    rw [far_A_closed c h0 h1]
    change -(4 * (25 - 12 * u + 2 * u ^ 2)) / (25 - 8 * u) ^ 2 ≤ 0
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith
    · positivity
  have ha1 : 0 ≤ U0 + A0 c := by
    dsimp only [U0]
    nlinarith [far_A_bound c h0 h1, (far_u_bounds c h0 h1).2]
  have ha2 : 0 ≤ U0 - A0 c := by
    dsimp only [U0]
    linarith
  have hv : 0 ≤ V0 := by
    unfold V0
    exact Real.log_nonneg (by norm_num)
  have hb0 : B0 c ≤ 0 := by
    have hb := far_B_bound c h0 h1
    have hl : 0 ≤ Real.log (5 / 4 : ℝ) :=
      Real.log_nonneg (by norm_num)
    nlinarith [sq_nonneg c]
  refine ⟨ha1, ?_, ha2, ?_⟩
  · have hb := far_B_lower c h0 h1
    linarith
  · linarith

/--
A numerical logarithmic estimate. The lower bound for `log(5/4)` comes
from `2^9 ≤ (5/4)^28`, avoiding a separate Taylor estimate.
-/
private lemma far_numeric_bound :
    (7 / 10 : ℝ) * (4 / 9) + (14 / 9) * Real.log (4 / 3) +
        4 / 125 - (4 / 9) * Real.log (5 / 4) < 173 / 250 := by
  have hp : (2 : ℝ) ^ 9 ≤ (5 / 4 : ℝ) ^ 28 := by
    norm_num
  have hl :=
    Real.log_le_log (by norm_num : 0 < (2 : ℝ) ^ 9) hp
  have hlog :
      9 * Real.log (2 : ℝ) ≤ 28 * Real.log (5 / 4 : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using hl
  have h4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    calc
      Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 * Real.log (2 : ℝ) := by
        rw [Real.log_pow] <;> norm_num
  have h43 :
      Real.log (4 / 3 : ℝ) =
        2 * Real.log (2 : ℝ) - Real.log (3 : ℝ) := by
    rw [Real.log_div (by norm_num : (4 : ℝ) ≠ 0)
      (by norm_num : (3 : ℝ) ≠ 0), h4]
  rw [h43]
  nlinarith only [hlog, Real.log_two_lt_d9, Real.log_three_gt_d9]

/-- Lemma 6.4: `√((U_R + A_R)(V_R + B_R)) + √((U_R - A_R)(V_R - B_R)) < 173/250` for `0 ≤ c ≤ 383/1000`. -/
theorem far_remainder : ∀ c : ℝ, 0 ≤ c → c ≤ 383 / 1000 → Rbound c < 173 / 250 := by
  intro c h0 h1
  obtain ⟨hx1, hy1, hx2, hy2⟩ := far_factors_nonneg c h0 h1
  have hr1 :
      Real.sqrt ((U0 + A0 c) * (V0 + B0 c)) ≤
        (U0 + A0 c) / 4 + (V0 + B0 c) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact add_nonneg (div_nonneg hx1 (by norm_num)) hy1
    · nlinarith only [
        sq_nonneg ((U0 + A0 c) / 4 - (V0 + B0 c))]
  have hr2 :
      Real.sqrt ((U0 - A0 c) * (V0 - B0 c)) ≤
        (9 / 20) * (U0 - A0 c) + (5 / 9) * (V0 - B0 c) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact add_nonneg
        (mul_nonneg (by norm_num) hx2)
        (mul_nonneg (by norm_num) hy2)
    · nlinarith only [
        sq_nonneg
          ((9 / 20 : ℝ) * (U0 - A0 c) -
            (5 / 9) * (V0 - B0 c))]
  have hR :
      Rbound c ≤
        (7 / 10) * U0 + (14 / 9) * V0 -
          (1 / 5) * A0 c + (4 / 9) * B0 c := by
    unfold Rbound
    linarith only [hr1, hr2]
  have hA := far_A_bound c h0 h1
  have hB := far_B_bound c h0 h1
  have hmain :
      Rbound c ≤
        (7 / 10) * U0 + (14 / 9) * V0 +
          4 / 125 - (4 / 9) * Real.log (5 / 4) := by
    linarith only [hR, hA, hB]
  apply lt_of_le_of_lt hmain
  simpa only [U0, V0] using far_numeric_bound

end Robinson.Proofs
