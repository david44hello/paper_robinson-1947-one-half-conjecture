/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Far

/-!
# Lemma 6.2: elimination of `r` and `κ`

The proof follows the one of another mathematician (private communication, 2026).
-/

@[expose] public section

namespace Robinson.Proofs

private lemma far_cos_concave :
    ConcaveOn ℝ (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) Real.cos := by
  first
  | exact Real.concaveOn_cos_Icc
  | exact concaveOn_cos_Icc
  | exact (Real.strictConcaveOn_cos_Icc).concaveOn
  | exact (strictConcaveOn_cos_Icc).concaveOn
  | exact Real.concaveOn_cos
  | exact concaveOn_cos
  | exact (Real.strictConcaveOn_cos).concaveOn
  | exact (strictConcaveOn_cos).concaveOn
  | have h :
        StrictConcaveOn ℝ
          (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) Real.cos := by
      exact?
    exact h.concaveOn
  | exact?

private lemma far_log_concave :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := by
  first
  | exact Real.concaveOn_log_Ioi
  | exact concaveOn_log_Ioi
  | exact (Real.strictConcaveOn_log_Ioi).concaveOn
  | exact (strictConcaveOn_log_Ioi).concaveOn
  | have h : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := by
      exact?
    exact h.concaveOn

private lemma far_neg_log_cos_convex :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun r : ℝ => -Real.log (Real.cos (1052 / 1000 * r))) := by
  have hangle :
      ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 →
        1052 / 1000 * r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro r hr
    constructor <;> nlinarith [hr.1, hr.2, Real.pi_gt_three]
  refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxangle := hangle hx
  have hyangle := hangle hy
  have hcx : 0 < Real.cos (1052 / 1000 * x) :=
    Real.cos_pos_of_mem_Ioo hxangle
  have hcy : 0 < Real.cos (1052 / 1000 * y) :=
    Real.cos_pos_of_mem_Ioo hyangle
  have hxclosed :
      1052 / 1000 * x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨le_of_lt hxangle.1, le_of_lt hxangle.2⟩
  have hyclosed :
      1052 / 1000 * y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨le_of_lt hyangle.1, le_of_lt hyangle.2⟩
  have hcos :=
    far_cos_concave.2 hxclosed hyclosed ha hb hab
  have hlog :=
    far_log_concave.2 hcx hcy ha hb hab
  simp only [smul_eq_mul] at hcos hlog ⊢
  have harg :
      a * (1052 / 1000 * x) + b * (1052 / 1000 * y) =
        1052 / 1000 * (a * x + b * y) := by
    ring
  rw [harg] at hcos
  have hmix :
      0 < a * Real.cos (1052 / 1000 * x) +
        b * Real.cos (1052 / 1000 * y) := by
    rcases lt_or_eq_of_le ha with ha' | ha'
    · exact add_pos_of_pos_of_nonneg
        (mul_pos ha' hcx) (mul_nonneg hb (le_of_lt hcy))
    · have hb' : b = 1 := by
        linarith only [ha', hab]
      simpa only [← ha', hb', zero_mul, one_mul, zero_add] using hcy
  have hmono := Real.log_le_log hmix hcos
  nlinarith only [hlog, hmono]

private lemma far_convex_chord
    {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    {a b r μ ν : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hab : a < b)
    (har : a ≤ r) (hrb : r ≤ b)
    (hfa : f a ≤ μ * a + ν) (hfb : f b ≤ μ * b + ν) :
    f r ≤ μ * r + ν := by
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, by linarith⟩
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb1⟩
  have hden : 0 < b - a := sub_pos.mpr hab
  have hα : 0 ≤ (b - r) / (b - a) :=
    div_nonneg (sub_nonneg.mpr hrb) (le_of_lt hden)
  have hβ : 0 ≤ (r - a) / (b - a) :=
    div_nonneg (sub_nonneg.mpr har) (le_of_lt hden)
  have hsum : (b - r) / (b - a) + (r - a) / (b - a) = 1 := by
    field_simp [ne_of_gt hden] <;> ring
  have hcomb :
      (b - r) / (b - a) * a + (r - a) / (b - a) * b = r := by
    field_simp [ne_of_gt hden] <;> ring
  calc
    f r ≤ (b - r) / (b - a) * f a + (r - a) / (b - a) * f b := by
      simpa only [smul_eq_mul, hcomb] using hf.2 ha hb hα hβ hsum
    _ ≤ (b - r) / (b - a) * (μ * a + ν) +
        (r - a) / (b - a) * (μ * b + ν) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hfa hα)
        (mul_le_mul_of_nonneg_left hfb hβ)
    _ = μ * ((b - r) / (b - a) * a + (r - a) / (b - a) * b) +
        ν * ((b - r) / (b - a) + (r - a) / (b - a)) := by ring
    _ = μ * r + ν := by rw [hcomb, hsum]; ring

private lemma far_quadratic
    (k μ : ℝ) (hk0 : 84 / 100 ≤ k) (hμ : μ ≤ 2) :
    (317 / 1000 * k + μ) ^ 2 +
        (1099 / 1000) ^ 2 * (1 - k ^ 2) ≤
      (317 / 1000 * (84 / 100) + μ) ^ 2 +
        (1099 / 1000) ^ 2 * (1 - (84 / 100 : ℝ) ^ 2) := by
  have hdec :
      2 * (317 / 1000) * μ -
        ((1099 / 1000 : ℝ) ^ 2 - (317 / 1000) ^ 2) *
          (k + 84 / 100) ≤ 0 := by
    nlinarith only [hk0, hμ]
  have hprod :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk0) hdec
  nlinarith only [hprod]

private lemma far_affine_radius
    (k r μ ν : ℝ)
    (hk0 : 84 / 100 ≤ k) (hk1 : k ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hμ : μ ≤ 2)
    (hM : 0 < 10547 / 10000 - ν)
    (hq :
      (317 / 1000 * (84 / 100) + μ) ^ 2 +
          (1099 / 1000) ^ 2 * (1 - (84 / 100 : ℝ) ^ 2) <
        (10547 / 10000 - ν) ^ 2)
    (hf : -Real.log (Real.cos (1052 / 1000 * r)) ≤ μ * r + ν) :
    317 / 1000 * k * r +
        1099 / 1000 * Real.sqrt (1 - k ^ 2) * Real.sqrt (1 - r ^ 2) -
        Real.log (Real.cos (1052 / 1000 * r)) < 10547 / 10000 := by
  have hk_nonneg : 0 ≤ k := by
    linarith only [hk0]
  have hk2 : 0 ≤ 1 - k ^ 2 := by
    nlinarith only [mul_nonneg hk_nonneg (sub_nonneg.mpr hk1), hk1]
  have hr2 : 0 ≤ 1 - r ^ 2 := by
    nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hr1), hr1]
  let a : ℝ := 317 / 1000 * k + μ
  let b : ℝ := 1099 / 1000 * Real.sqrt (1 - k ^ 2)
  let s : ℝ := Real.sqrt (1 - r ^ 2)
  let M : ℝ := 10547 / 10000 - ν
  have hunit : r ^ 2 + s ^ 2 = 1 := by
    dsimp only [s]
    rw [Real.sq_sqrt hr2]
    ring
  have hb2 : b ^ 2 = (1099 / 1000) ^ 2 * (1 - k ^ 2) := by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt hk2]
  have hcs : (a * r + b * s) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    have h :
        (a * r + b * s) ^ 2 ≤
          (a ^ 2 + b ^ 2) * (r ^ 2 + s ^ 2) := by
      nlinarith only [sq_nonneg (a * s - b * r)]
    simpa only [hunit, mul_one] using h
  have hquad :
      a ^ 2 + b ^ 2 ≤
        (317 / 1000 * (84 / 100) + μ) ^ 2 +
          (1099 / 1000) ^ 2 * (1 - (84 / 100 : ℝ) ^ 2) := by
    rw [hb2]
    exact far_quadratic k μ hk0 hμ
  have hsq : (a * r + b * s) ^ 2 < M ^ 2 :=
    lt_of_le_of_lt (le_trans hcs hquad) hq
  have hM' : 0 < M := hM
  have hlt : a * r + b * s < M := by
    by_contra hn
    have hge : M ≤ a * r + b * s := le_of_not_gt hn
    have hsum : 0 ≤ a * r + b * s + M := by
      linarith only [hge, hM']
    have hp := mul_nonneg (sub_nonneg.mpr hge) hsum
    nlinarith only [hp, hsq]
  dsimp only [a, b, s, M] at hlt
  nlinarith only [hlt, hf]

/-- For `k ∈ [0.84, 1]` and `r ∈ [0, 1]`:
`0.317 k r + 1.099 √(1 - k²) √(1 - r²) - log cos(1.052 r) < 1.0547`. -/
theorem far_radius
    (hA : -Real.log (Real.cos (1052 / 1000 * (9 / 10))) < 53738 / 100000)
    (hB : -Real.log (Real.cos (1052 / 1000 * (95 / 100))) < 6147 / 10000)
    (hC : -Real.log (Real.cos (1052 / 1000)) < 70152 / 100000)
    (k r : ℝ) (hk0 : 84 / 100 ≤ k) (hk1 : k ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    317 / 1000 * k * r + 1099 / 1000 * Real.sqrt (1 - k ^ 2) * Real.sqrt (1 - r ^ 2) -
      Real.log (Real.cos (1052 / 1000 * r)) < 10547 / 10000 := by
  have hconv := far_neg_log_cos_convex
  by_cases hra : r ≤ (9 / 10 : ℝ)
  · refine far_affine_radius k r (26869 / 45000) 0 hk0 hk1 hr0 hr1
      (by norm_num) (by norm_num) (by norm_num) ?_
    refine far_convex_chord hconv (a := 0) (b := 9 / 10)
      (by norm_num) (by norm_num) (by norm_num) hr0 hra ?_ ?_
    · norm_num
    · convert le_of_lt hA using 1 <;> norm_num
  · have hra' : (9 / 10 : ℝ) ≤ r := by linarith
    by_cases hrb : r ≤ (95 / 100 : ℝ)
    · refine far_affine_radius k r (1933 / 1250) (-42719 / 50000)
        hk0 hk1 hr0 hr1
        (by norm_num) (by norm_num) (by norm_num) ?_
      refine far_convex_chord hconv (a := 9 / 10) (b := 95 / 100)
        (by norm_num) (by norm_num) (by norm_num) hra' hrb ?_ ?_
      · convert le_of_lt hA using 1 <;> norm_num
      · convert le_of_lt hB using 1 <;> norm_num
    · have hrb' : (95 / 100 : ℝ) ≤ r := by linarith
      refine far_affine_radius k r (4341 / 2500) (-3234 / 3125)
        hk0 hk1 hr0 hr1
        (by norm_num) (by norm_num) (by norm_num) ?_
      refine far_convex_chord hconv (a := 95 / 100) (b := 1)
        (by norm_num) (by norm_num) (by norm_num) hrb' hr1 ?_ ?_
      · convert le_of_lt hB using 1 <;> norm_num
      · convert le_of_lt hC using 1 <;> norm_num

end Robinson.Proofs
