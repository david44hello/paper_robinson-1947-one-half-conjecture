/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Far

/-!
# Lemma 6.2: elimination of `θ`

The proof follows the one of another mathematician (private communication, 2026).
-/

@[expose] public section

namespace Robinson.Proofs

private lemma far_angle_log3_bounds :
    (10986 / 10000 : ℝ) < Llog3 ∧ Llog3 < (10987 / 10000 : ℝ) := by
  constructor
  · dsimp [Llog3]
    linarith [Real.log_three_gt_d9]
  · dsimp [Llog3]
    linarith [Real.log_three_lt_d9]

private lemma far_angle_radicand_bounds (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 317 / 1000) :
    1 < Llog3 ^ 2 - x ^ 2 ∧
      Llog3 ^ 2 - x ^ 2 < (11 / 10 : ℝ) ^ 2 := by
  obtain ⟨hLlo, hLhi⟩ := far_angle_log3_bounds
  have hsumlo : 0 < Llog3 + 10986 / 10000 := by linarith
  have hsumhi : 0 < 10987 / 10000 + Llog3 := by linarith
  have hsqlo := mul_pos (sub_pos.mpr hLlo) hsumlo
  have hsqhi := mul_pos (sub_pos.mpr hLhi) hsumhi
  have hxprod := mul_nonneg (sub_nonneg.mpr hx1)
    (show 0 ≤ 317 / 1000 + x by linarith)
  constructor
  · nlinarith
  · nlinarith [sq_nonneg x]

private lemma far_angle_root_bounds (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 317 / 1000) :
    1 < Real.sqrt (Llog3 ^ 2 - x ^ 2) ∧
      Real.sqrt (Llog3 ^ 2 - x ^ 2) < 11 / 10 := by
  obtain ⟨hradlo, hradhi⟩ := far_angle_radicand_bounds x hx0 hx1
  have hrad0 : 0 ≤ Llog3 ^ 2 - x ^ 2 := by linarith
  have hsquare := Real.sq_sqrt hrad0
  have hroot0 := Real.sqrt_nonneg (Llog3 ^ 2 - x ^ 2)
  constructor
  · by_contra h
    have hle : Real.sqrt (Llog3 ^ 2 - x ^ 2) ≤ 1 := le_of_not_gt h
    have hprod := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 1 + Real.sqrt (Llog3 ^ 2 - x ^ 2) by linarith)
    nlinarith
  · nlinarith [sq_nonneg (Real.sqrt (Llog3 ^ 2 - x ^ 2) - 11 / 10)]

private lemma far_angle_argument_bounds (x r : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 317 / 1000)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ Real.sqrt (Llog3 ^ 2 - x ^ 2) * r ∧
      Real.sqrt (Llog3 ^ 2 - x ^ 2) * r ≤ 11 / 10 := by
  have hb := far_angle_root_bounds x hx0 hx1
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg _) hr0
  · calc
      Real.sqrt (Llog3 ^ 2 - x ^ 2) * r ≤
          Real.sqrt (Llog3 ^ 2 - x ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hr1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (Llog3 ^ 2 - x ^ 2) := mul_one _
      _ ≤ 11 / 10 := le_of_lt hb.2

private lemma far_angle_cos_pos (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 11 / 10) :
    0 < Real.cos t := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_gt_three]

private lemma far_angle_endpoint_root_lt :
    Real.sqrt (Llog3 ^ 2 - (317 / 1000 : ℝ) ^ 2) < 1052 / 1000 := by
  obtain ⟨hLlo, hLhi⟩ := far_angle_log3_bounds
  have hsumhi : 0 < 10987 / 10000 + Llog3 := by linarith
  have hsqhi := mul_pos (sub_pos.mpr hLhi) hsumhi
  have hrad := far_angle_radicand_bounds (317 / 1000) (by norm_num) (by norm_num)
  have hrad0 : 0 ≤ Llog3 ^ 2 - (317 / 1000 : ℝ) ^ 2 := by
    linarith [hrad.1]
  have hsquare := Real.sq_sqrt hrad0
  have hroot0 := Real.sqrt_nonneg (Llog3 ^ 2 - (317 / 1000 : ℝ) ^ 2)
  nlinarith [sq_nonneg
    (Real.sqrt (Llog3 ^ 2 - (317 / 1000 : ℝ) ^ 2) - 1052 / 1000)]

private lemma far_angle_hasDerivAt (k r x : ℝ)
    (hrad : 0 < Llog3 ^ 2 - x ^ 2)
    (hcos : Real.cos (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r) ≠ 0) :
    HasDerivAt
      (fun y : ℝ =>
        k * y * r - Real.log (Real.cos (Real.sqrt (Llog3 ^ 2 - y ^ 2) * r)))
      (r * (k - x / Real.sqrt (Llog3 ^ 2 - x ^ 2) *
        Real.tan (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r))) x := by
  have hb : Real.sqrt (Llog3 ^ 2 - x ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hrad)
  have hrad' :
      HasDerivAt (fun y : ℝ => Llog3 ^ 2 - y ^ 2) (-(2 * x)) x := by
    convert (hasDerivAt_const x (Llog3 ^ 2)).sub
      ((hasDerivAt_id x).pow 2) using 1 <;>
      first
      | rfl
      | (solve | funext y; dsimp; ring)
      | (dsimp; ring)
  have hb' :
      HasDerivAt (fun y : ℝ => Real.sqrt (Llog3 ^ 2 - y ^ 2))
        (-x / Real.sqrt (Llog3 ^ 2 - x ^ 2)) x := by
    convert (Real.hasDerivAt_sqrt (ne_of_gt hrad)).comp x hrad' using 1 <;>
      first
      | rfl
      | (field_simp [hb] <;> ring)
  have hlinear := ((hasDerivAt_id x).const_mul k).mul_const r
  have hlog := ((hb'.mul_const r).cos).log hcos
  have hcoeff :
      r * (k - x / Real.sqrt (Llog3 ^ 2 - x ^ 2) *
          Real.tan (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r)) =
        k * 1 * r -
          (-Real.sin (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r) *
            (-x / Real.sqrt (Llog3 ^ 2 - x ^ 2) * r) /
              Real.cos (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r)) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hb, hcos] <;> ring
  rw [hcoeff]
  exact hlinear.sub hlog

private lemma far_angle_monotone (hTan : Real.tan (11 / 10) < 2)
    (k r : ℝ) (hk0 : 84 / 100 ≤ k) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MonotoneOn
      (fun x : ℝ =>
        k * x * r - Real.log (Real.cos (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r)))
      (Set.Icc (0 : ℝ) (317 / 1000)) := by
  let F : ℝ → ℝ := fun x =>
    k * x * r - Real.log (Real.cos (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r))
  change MonotoneOn F (Set.Icc (0 : ℝ) (317 / 1000))
  have hD (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (317 / 1000)) :
      HasDerivAt F
        (r * (k - x / Real.sqrt (Llog3 ^ 2 - x ^ 2) *
          Real.tan (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r))) x := by
    have hrad := far_angle_radicand_bounds x hx.1 hx.2
    have harg := far_angle_argument_bounds x r hx.1 hx.2 hr0 hr1
    have hpos := far_angle_cos_pos
      (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r) harg.1 harg.2
    exact far_angle_hasDerivAt k r x (by linarith [hrad.1]) (ne_of_gt hpos)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · intro x hx
    exact (hD x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) (317 / 1000) := interior_subset hx
    rw [(hD x hx').deriv]
    have hb := far_angle_root_bounds x hx'.1 hx'.2
    have hb0 : 0 < Real.sqrt (Llog3 ^ 2 - x ^ 2) := by linarith [hb.1]
    have harg := far_angle_argument_bounds x r hx'.1 hx'.2 hr0 hr1
    have htan :
        Real.tan (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r) ≤
          Real.tan (11 / 10) := by
      apply Real.strictMonoOn_tan.monotoneOn
      · constructor <;> linarith [harg.1, harg.2, Real.pi_gt_three]
      · constructor <;> linarith [Real.pi_gt_three]
      · exact harg.2
    have hq0 : 0 ≤ x / Real.sqrt (Llog3 ^ 2 - x ^ 2) :=
      div_nonneg hx'.1 (Real.sqrt_nonneg _)
    have hq1 : x / Real.sqrt (Llog3 ^ 2 - x ^ 2) ≤ 317 / 1000 := by
      apply (div_le_iff₀ hb0).2
      nlinarith [hx'.2, hb.1]
    have hprod :
        x / Real.sqrt (Llog3 ^ 2 - x ^ 2) *
            Real.tan (Real.sqrt (Llog3 ^ 2 - x ^ 2) * r) ≤
          (317 / 1000 : ℝ) * 2 := by
      calc
        _ ≤ x / Real.sqrt (Llog3 ^ 2 - x ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (le_of_lt (lt_of_le_of_lt htan hTan)) hq0
        _ ≤ (317 / 1000 : ℝ) * 2 :=
          mul_le_mul_of_nonneg_right hq1 (by norm_num)
    exact mul_nonneg hr0 (by linarith)

/-- For fixed `k ∈ [0.84, 1]` and `r ∈ [0, 1]` the function `X ↦ k X r - log cos(√(L² - X²) r)` is nondecreasing on
`[0, 0.317]`, and at `X = 0.317` the root is less than `1.052`. -/
theorem far_angle (hTan : Real.tan (11 / 10) < 2)
    (k X r : ℝ) (hk0 : 84 / 100 ≤ k) (hk1 : k ≤ 1) (hX0 : 0 ≤ X) (hX1 : X ≤ 317 / 1000)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    k * X * r - Real.log (Real.cos (Real.sqrt (Llog3 ^ 2 - X ^ 2) * r)) ≤
      317 / 1000 * k * r - Real.log (Real.cos (1052 / 1000 * r)) := by
  have hmono := far_angle_monotone hTan k r hk0 hr0 hr1
  have hstep :
      k * X * r - Real.log (Real.cos (Real.sqrt (Llog3 ^ 2 - X ^ 2) * r)) ≤
        k * (317 / 1000) * r -
          Real.log (Real.cos (Real.sqrt (Llog3 ^ 2 - (317 / 1000 : ℝ) ^ 2) * r)) :=
    hmono ⟨hX0, hX1⟩ ⟨by norm_num, le_rfl⟩ hX1
  have harg0 :
      0 ≤ Real.sqrt (Llog3 ^ 2 - (317 / 1000 : ℝ) ^ 2) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr0
  have hbig0 : 0 ≤ (1052 / 1000 : ℝ) * r :=
    mul_nonneg (by norm_num) hr0
  have hbig1 : (1052 / 1000 : ℝ) * r ≤ 1052 / 1000 := by
    nlinarith
  have hbigpi : (1052 / 1000 : ℝ) * r ≤ Real.pi := by
    linarith [Real.pi_gt_three]
  have harg_le :
      Real.sqrt (Llog3 ^ 2 - (317 / 1000 : ℝ) ^ 2) * r ≤
        (1052 / 1000 : ℝ) * r :=
    mul_le_mul_of_nonneg_right (le_of_lt far_angle_endpoint_root_lt) hr0
  have hcospos : 0 < Real.cos ((1052 / 1000 : ℝ) * r) :=
    far_angle_cos_pos _ hbig0 (by linarith)
  have hcosle :
      Real.cos ((1052 / 1000 : ℝ) * r) ≤
        Real.cos (Real.sqrt (Llog3 ^ 2 - (317 / 1000 : ℝ) ^ 2) * r) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨harg0, le_trans harg_le hbigpi⟩
      ⟨hbig0, hbigpi⟩ harg_le
  have hlogle := Real.log_le_log hcospos hcosle
  calc
    _ ≤ k * (317 / 1000) * r -
        Real.log (Real.cos (Real.sqrt (Llog3 ^ 2 - (317 / 1000 : ℝ) ^ 2) * r)) :=
      hstep
    _ ≤ 317 / 1000 * k * r - Real.log (Real.cos (1052 / 1000 * r)) := by
      nlinarith only [hlogle]

end Robinson.Proofs
