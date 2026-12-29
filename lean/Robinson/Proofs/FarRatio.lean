/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Far

/-!
# Lemma 6.2: bounds for `X = 2u_o`, `b₁` and `2v_o / b₁`

The proof follows the one of another mathematician (private communication, 2026).
-/

@[expose] public section

namespace Robinson.Proofs

/-- On `[0, 1)`, artanh lies above the identity. -/
private lemma far_self_le_artanh
    (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    y ≤ Real.artanh y := by
  let f : ℝ → ℝ :=
    fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  let fp : ℝ → ℝ :=
    fun t => (1 + t)⁻¹ + (1 - t)⁻¹ - 2
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt f (fp t) t := by
    intro t ht
    have hp : 0 < 1 + t := by
      linarith only [ht.1]
    have hm : 0 < 1 - t := by
      linarith only [ht.2, hy1]
    dsimp [f, fp]
    convert
      ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log hp.ne').sub
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log hm.ne')).sub
        ((hasDerivAt_id t).const_mul 2) using 1 <;>
      (try funext s) <;> dsimp <;> ring
  have hfp : ∀ t ∈ Set.Icc (0 : ℝ) y, 0 ≤ fp t := by
    intro t ht
    have hp : 0 < 1 + t := by
      linarith only [ht.1]
    have hm : 0 < 1 - t := by
      linarith only [ht.2, hy1]
    have heq : fp t = 2 * t ^ 2 / ((1 + t) * (1 - t)) := by
      dsimp [fp]
      field_simp [hp.ne', hm.ne'] <;> ring
    rw [heq]
    exact div_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg t))
      (le_of_lt (mul_pos hp hm))
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) y)
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact
        (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact hfp t (interior_subset ht)
  have hfnonneg : 0 ≤ f y := by
    have hh := hmono
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) y from ⟨le_rfl, hy0⟩)
      (show y ∈ Set.Icc (0 : ℝ) y from ⟨hy0, le_rfl⟩)
      hy0
    simpa [f] using hh
  have hdomain : y ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith only [hy0], le_of_lt hy1⟩
  have hp : 1 + y ≠ 0 := ne_of_gt (by linarith only [hy0])
  have hm : 1 - y ≠ 0 := ne_of_gt (by linarith only [hy1])
  rw [Real.artanh_eq_half_log hdomain, Real.log_div hp hm]
  dsimp [f] at hfnonneg
  linarith only [hfnonneg]

/-- The two artanh estimates needed for the algebraic bounds. -/
private lemma far_artanh_estimates
    (hArtanh : Real.artanh (3064 / 10000) < 317 / 1000)
    (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 383 / 1000) :
    4 * c / 5 ≤ Real.artanh (4 * c / 5) ∧
      Real.artanh (4 * c / 5) ≤ 317 / 1000 := by
  have hy0 : 0 ≤ 4 * c / 5 := by
    linarith only [h0]
  have hy1 : 4 * c / 5 < 1 := by
    linarith only [h1]
  constructor
  · exact far_self_le_artanh (4 * c / 5) hy0 hy1
  · have hmono :
        Real.artanh (4 * c / 5) ≤ Real.artanh (3064 / 10000) := by
      apply Real.artanh_le_artanh
      · linarith only [hy0]
      · norm_num
      · linarith only [h1]
    exact hmono.trans (le_of_lt hArtanh)

/-- The chord lower bound for the arctangent expression. -/
private lemma far_arctan_chord
    (hZero : 927 / 1000 < Real.arctan (4 / 3))
    (hEnd : 88755 / 100000 < Real.arctan ((4 / 3) * Real.sqrt (85 / 100)))
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 15 / 100) :
    927 / 1000 - 263 / 1000 * x ≤
      Real.arctan ((4 / 3) * Real.sqrt (1 - x)) := by
  let G : ℝ → ℝ :=
    fun t => Real.arctan ((4 / 3) * Real.sqrt (1 - t))
  let gp : ℝ → ℝ :=
    fun t => -6 / ((25 - 16 * t) * Real.sqrt (1 - t))

  have hd :
      ∀ t ∈ Set.Icc (0 : ℝ) (15 / 100), HasDerivAt G (gp t) t := by
    intro t ht
    have hs : 0 < 1 - t := by
      linarith only [ht.2]
    have hsqrt : 0 < Real.sqrt (1 - t) :=
      Real.sqrt_pos.mpr hs
    have hpoly : 0 < 25 - 16 * t := by
      linarith only [ht.2]
    have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t :=
      Real.sq_sqrt hs.le
    have hbase : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      convert
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1 <;>
        (try funext s) <;> (try dsimp) <;> ring
    have hraw := ((hbase.sqrt hs.ne').const_mul (4 / 3 : ℝ)).arctan
    have hden :
        1 + ((4 / 3 : ℝ) * Real.sqrt (1 - t)) ^ 2 =
          (25 - 16 * t) / 9 := by
      nlinarith only [hsq]
    have heq :
        1 / (1 + ((4 / 3 : ℝ) * Real.sqrt (1 - t)) ^ 2) *
            ((4 / 3 : ℝ) * (-1 / (2 * Real.sqrt (1 - t)))) =
          gp t := by
      rw [hden]
      dsimp [gp]
      field_simp [hsqrt.ne', hpoly.ne'] <;> ring
    rw [heq] at hraw
    exact hraw

  have hanti : AntitoneOn gp (Set.Icc (0 : ℝ) (15 / 100)) := by
    intro a ha b hb hab
    have hpa : 0 < 25 - 16 * a := by
      linarith only [ha.2]
    have hpb : 0 < 25 - 16 * b := by
      linarith only [hb.2]
    have hsa : 0 < Real.sqrt (1 - a) :=
      Real.sqrt_pos.mpr (by linarith only [ha.2])
    have hsb : 0 < Real.sqrt (1 - b) :=
      Real.sqrt_pos.mpr (by linarith only [hb.2])
    have hden :
        (25 - 16 * b) * Real.sqrt (1 - b) ≤
          (25 - 16 * a) * Real.sqrt (1 - a) :=
      mul_le_mul
        (by linarith only [hab])
        (Real.sqrt_le_sqrt (by linarith only [hab]))
        (Real.sqrt_nonneg (1 - b))
        hpa.le
    dsimp [gp]
    apply (div_le_div_iff₀ (mul_pos hpb hsb) (mul_pos hpa hsa)).2
    nlinarith only [hden]

  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (15 / 100)) G := by
    apply AntitoneOn.concaveOn_of_deriv
      (convex_Icc (0 : ℝ) (15 / 100))
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact
        (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro a ha b hb hab
      rw [(hd b (interior_subset hb)).deriv,
        (hd a (interior_subset ha)).deriv]
      exact hanti (interior_subset ha) (interior_subset hb) hab

  have hg0 : (927 / 1000 : ℝ) ≤ G 0 := by
    simpa [G] using (le_of_lt hZero)
  have hge : (88755 / 100000 : ℝ) ≤ G (15 / 100) := by
    have harg : (1 : ℝ) - 15 / 100 = 85 / 100 := by
      norm_num
    simpa only [G, harg] using (le_of_lt hEnd)

  have hw0 : 0 ≤ 1 - (20 / 3 : ℝ) * x := by
    linarith only [hx1]
  have hw1 : 0 ≤ (20 / 3 : ℝ) * x := by
    positivity
  have hsum :
      (1 - (20 / 3 : ℝ) * x) + (20 / 3 : ℝ) * x = 1 := by
    ring
  have hpoint :
      (1 - (20 / 3 : ℝ) * x) * 0 +
          ((20 / 3 : ℝ) * x) * (15 / 100) = x := by
    ring
  have hchord :
      (1 - (20 / 3 : ℝ) * x) * G 0 +
          ((20 / 3 : ℝ) * x) * G (15 / 100) ≤ G x := by
    have hh := hconc.2
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (15 / 100) by norm_num)
      (show (15 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) (15 / 100) by norm_num)
      hw0 hw1 hsum
    simp only [smul_eq_mul] at hh
    rw [hpoint] at hh
    exact hh

  calc
    927 / 1000 - 263 / 1000 * x =
        (1 - (20 / 3 : ℝ) * x) * (927 / 1000) +
          ((20 / 3 : ℝ) * x) * (88755 / 100000) := by ring
    _ ≤ (1 - (20 / 3 : ℝ) * x) * G 0 +
          ((20 / 3 : ℝ) * x) * G (15 / 100) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hg0 hw0)
        (mul_le_mul_of_nonneg_left hge hw1)
    _ ≤ G x := hchord

/-- For `0 ≤ c ≤ 0.383`: `0 ≤ 2u_o ≤ 0.317`, `b₁ > 0`, and `0.84 b₁ ≤ 2v_o ≤ b₁`. -/
theorem far_ratio
    (hArtanh : Real.artanh (3064 / 10000) < 317 / 1000)
    (hZero : 927 / 1000 < Real.arctan (4 / 3))
    (hEnd : 88755 / 100000 < Real.arctan ((4 / 3) * Real.sqrt (85 / 100)))
    (hOne : Real.arctan (4 / 3) ≤ 1)
    (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 383 / 1000) :
    0 ≤ 2 * uo c ∧ 2 * uo c ≤ 317 / 1000 ∧ 0 < b1 c ∧
      84 / 100 * b1 c ≤ 2 * vo c ∧ 2 * vo c ≤ b1 c := by
  let X : ℝ := Real.artanh (4 * c / 5)
  have hXa := far_artanh_estimates hArtanh c h0 h1
  have hXlower : 4 * c / 5 ≤ X := hXa.1
  have hXupper : X ≤ 317 / 1000 := hXa.2
  have hXnonneg : 0 ≤ X := by
    linarith only [h0, hXlower]
  have hXeq : 2 * uo c = X := by
    dsimp [uo, X]
    ring
  have hVeq :
      2 * vo c = Real.arctan ((4 / 3) * Real.sqrt (1 - c ^ 2)) := by
    dsimp [vo]
    ring

  have hc2lo : 0 ≤ c ^ 2 := sq_nonneg c
  have hc2hi : c ^ 2 ≤ (15 / 100 : ℝ) := by
    have hp : 0 ≤ (383 / 1000 - c) * (383 / 1000 + c) :=
      mul_nonneg
        (by linarith only [h1])
        (by linarith only [h0])
    nlinarith only [hp]

  have hLlo : (10986 / 10000 : ℝ) < Llog3 := by
    unfold Llog3
    linarith [Real.log_three_gt_d9]
  have hLhi : Llog3 < (10987 / 10000 : ℝ) := by
    unfold Llog3
    linarith [Real.log_three_lt_d9]
  have hLsqlo : (10986 / 10000 : ℝ) ^ 2 < Llog3 ^ 2 := by
    have hp :
        0 < (Llog3 - 10986 / 10000) * (Llog3 + 10986 / 10000) :=
      mul_pos
        (sub_pos.mpr hLlo)
        (by linarith only [hLlo])
    nlinarith only [hp]
  have hLsqhi : Llog3 ^ 2 ≤ (10987 / 10000 : ℝ) ^ 2 := by
    have hp :
        0 ≤ (10987 / 10000 - Llog3) * (10987 / 10000 + Llog3) :=
      mul_nonneg
        (by linarith only [hLhi])
        (by linarith only [hLlo])
    nlinarith only [hp]

  have hXsqhi : X ^ 2 ≤ (317 / 1000 : ℝ) ^ 2 := by
    have hp : 0 ≤ (317 / 1000 - X) * (317 / 1000 + X) :=
      mul_nonneg
        (sub_nonneg.mpr hXupper)
        (by linarith only [hXnonneg])
    nlinarith only [hp]
  have hXsqlo : (16 / 25 : ℝ) * c ^ 2 ≤ X ^ 2 := by
    have hp : 0 ≤ (X - 4 * c / 5) * (X + 4 * c / 5) :=
      mul_nonneg
        (sub_nonneg.mpr hXlower)
        (by linarith only [hXnonneg, h0])
    nlinarith only [hp]

  have hb1def : b1 c = Real.sqrt (Llog3 ^ 2 - X ^ 2) := by
    unfold b1
    congr 1
    have hsq := congrArg (fun t : ℝ => t ^ 2) hXeq
    nlinarith only [hsq]

  have hrad : (1 : ℝ) ≤ Llog3 ^ 2 - X ^ 2 := by
    nlinarith only [hLsqlo, hXsqhi]
  have hb1ge : (1 : ℝ) ≤ b1 c := by
    rw [hb1def]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hrad
  have hb1pos : 0 < b1 c :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hb1ge

  have hqnonneg :
      0 ≤ (1099 / 1000 : ℝ) - 29 / 100 * c ^ 2 := by
    linarith only [hc2hi]
  have hradupper :
      Llog3 ^ 2 - X ^ 2 ≤
        ((1099 / 1000 : ℝ) - 29 / 100 * c ^ 2) ^ 2 := by
    nlinarith only [hLsqhi, hXsqlo, hc2lo, sq_nonneg (c ^ 2)]
  have hb1upper :
      b1 c ≤ (1099 / 1000 : ℝ) - 29 / 100 * c ^ 2 := by
    calc
      b1 c = Real.sqrt (Llog3 ^ 2 - X ^ 2) := hb1def
      _ ≤ Real.sqrt (((1099 / 1000 : ℝ) - 29 / 100 * c ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt hradupper
      _ = (1099 / 1000 : ℝ) - 29 / 100 * c ^ 2 :=
        Real.sqrt_sq hqnonneg

  have hVlower :
      927 / 1000 - 263 / 1000 * c ^ 2 ≤
        Real.arctan ((4 / 3) * Real.sqrt (1 - c ^ 2)) :=
    far_arctan_chord hZero hEnd (c ^ 2) hc2lo hc2hi
  have hcomparison :
      (84 / 100 : ℝ) * (1099 / 1000 - 29 / 100 * c ^ 2) ≤
        927 / 1000 - 263 / 1000 * c ^ 2 := by
    linarith only [hc2hi]
  have hratio_lower :
      84 / 100 * b1 c ≤
        Real.arctan ((4 / 3) * Real.sqrt (1 - c ^ 2)) := by
    calc
      84 / 100 * b1 c ≤
          (84 / 100 : ℝ) * (1099 / 1000 - 29 / 100 * c ^ 2) :=
        mul_le_mul_of_nonneg_left hb1upper (by norm_num)
      _ ≤ 927 / 1000 - 263 / 1000 * c ^ 2 := hcomparison
      _ ≤ Real.arctan ((4 / 3) * Real.sqrt (1 - c ^ 2)) := hVlower

  have hsqrtle : Real.sqrt (1 - c ^ 2) ≤ 1 := by
    calc
      Real.sqrt (1 - c ^ 2) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by nlinarith only [hc2lo])
      _ = 1 := Real.sqrt_one
  have hratio_upper :
      Real.arctan ((4 / 3) * Real.sqrt (1 - c ^ 2)) ≤ b1 c := by
    calc
      Real.arctan ((4 / 3) * Real.sqrt (1 - c ^ 2)) ≤
          Real.arctan (4 / 3) := by
        have harg :
            (4 / 3 : ℝ) * Real.sqrt (1 - c ^ 2) ≤ 4 / 3 := by
          nlinarith only [hsqrtle]
        exact Real.arctan_strictMono.monotone harg
      _ ≤ 1 := hOne
      _ ≤ b1 c := hb1ge

  refine ⟨?_, ?_, hb1pos, ?_, ?_⟩
  · rw [hXeq]
    exact hXnonneg
  · rw [hXeq]
    exact hXupper
  · rw [hVeq]
    exact hratio_lower
  · rw [hVeq]
    exact hratio_upper

end Robinson.Proofs
