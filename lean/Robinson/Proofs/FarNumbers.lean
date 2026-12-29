/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Far

/-!
# Lemma 6.2: numerical bounds

The proof follows the one of another mathematician (private communication, 2026).
-/

@[expose] public section

namespace Robinson.Proofs

open scoped BigOperators

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private noncomputable def farCosLower (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
    x ^ 8 / 40320 - x ^ 10 / 3628800

private noncomputable def farCosUpper (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320

private noncomputable def farSinLower (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

private noncomputable def farSinUpper (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880

private noncomputable def farExpLower (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 +
    x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320

private lemma far_le_of_deriv_le
    {f g f' g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hzero : f 0 ≤ g 0)
    (hderiv : ∀ t, 0 ≤ t → f' t ≤ g' t)
    (x : ℝ) (hx : 0 ≤ x) :
    f x ≤ g x := by
  have hm : MonotoneOn (fun t => g t - f t) (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · intro t _
      exact ((hg t).sub (hf t)).continuousAt.continuousWithinAt
    · intro t _
      exact ((hg t).sub (hf t)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      calc
        0 ≤ g' t - f' t := sub_nonneg.mpr (hderiv t ht0)
        _ = deriv (fun u => g u - f u) t :=
          ((hg t).sub (hf t)).deriv.symm
  have h : g 0 - f 0 ≤ g x - f x :=
    hm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
  linarith

/-- Alternating Taylor bounds on `[0, ∞)`. -/
private lemma far_trig_poly_bounds (x : ℝ) (hx : 0 ≤ x) :
    farCosLower x ≤ Real.cos x ∧
      Real.cos x ≤ farCosUpper x ∧
      farSinLower x ≤ Real.sin x ∧
      Real.sin x ≤ farSinUpper x := by
  let p3 : ℝ → ℝ := fun t => t - t ^ 3 / 6
  let p4 : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24
  let p5 : ℝ → ℝ := fun t => p3 t + t ^ 5 / 120
  let p6 : ℝ → ℝ := fun t => p4 t - t ^ 6 / 720

  have d3 (t : ℝ) : HasDerivAt p3 (1 - t ^ 2 / 2) t := by
    convert (hasDerivAt_id t).sub
      (((hasDerivAt_id t).pow 3).div_const 6) using 1 <;>
      (try funext u) <;>
      dsimp [p3] <;> ring

  have d4 (t : ℝ) : HasDerivAt p4 (-p3 t) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_id t).pow 2).div_const 2)).add
      (((hasDerivAt_id t).pow 4).div_const 24) using 1 <;>
      (try funext u) <;>
      dsimp [p3, p4] <;> ring

  have d5 (t : ℝ) : HasDerivAt p5 (p4 t) t := by
    convert (d3 t).add
      (((hasDerivAt_id t).pow 5).div_const 120) using 1 <;>
      (try funext u) <;>
      dsimp [p3, p4, p5] <;> ring

  have d6 (t : ℝ) : HasDerivAt p6 (-p5 t) t := by
    convert (d4 t).sub
      (((hasDerivAt_id t).pow 6).div_const 720) using 1 <;>
      (try funext u) <;>
      dsimp [p3, p4, p5, p6] <;> ring

  have d7 (t : ℝ) : HasDerivAt farSinLower (p6 t) t := by
    convert (d5 t).sub
      (((hasDerivAt_id t).pow 7).div_const 5040) using 1 <;>
      (try funext u) <;>
      dsimp [farSinLower, p3, p4, p5, p6] <;> ring

  have d8 (t : ℝ) : HasDerivAt farCosUpper (-farSinLower t) t := by
    convert (d6 t).add
      (((hasDerivAt_id t).pow 8).div_const 40320) using 1 <;>
      (try funext u) <;>
      dsimp [farCosUpper, farSinLower, p3, p4, p5, p6] <;> ring

  have d9 (t : ℝ) : HasDerivAt farSinUpper (farCosUpper t) t := by
    convert (d7 t).add
      (((hasDerivAt_id t).pow 9).div_const 362880) using 1 <;>
      (try funext u) <;>
      dsimp [farSinUpper, farSinLower, farCosUpper] <;> ring

  have d10 (t : ℝ) : HasDerivAt farCosLower (-farSinUpper t) t := by
    convert (d8 t).sub
      (((hasDerivAt_id t).pow 10).div_const 3628800) using 1 <;>
      (try funext u) <;>
      dsimp [farCosLower, farCosUpper, farSinUpper, farSinLower] <;> ring

  have h3 (t : ℝ) (ht : 0 ≤ t) : p3 t ≤ Real.sin t := by
    exact far_le_of_deriv_le d3 Real.hasDerivAt_sin
      (by norm_num [p3])
      (by
        intro u _
        exact Real.one_sub_sq_div_two_le_cos (x := u))
      t ht

  have h4 (t : ℝ) (ht : 0 ≤ t) : Real.cos t ≤ p4 t := by
    exact far_le_of_deriv_le Real.hasDerivAt_cos d4
      (by norm_num [p4])
      (by
        intro u hu
        exact neg_le_neg (h3 u hu))
      t ht

  have h5 (t : ℝ) (ht : 0 ≤ t) : Real.sin t ≤ p5 t := by
    exact far_le_of_deriv_le Real.hasDerivAt_sin d5
      (by norm_num [p5, p3])
      (by
        intro u hu
        exact h4 u hu)
      t ht

  have h6 (t : ℝ) (ht : 0 ≤ t) : p6 t ≤ Real.cos t := by
    exact far_le_of_deriv_le d6 Real.hasDerivAt_cos
      (by norm_num [p6, p4])
      (by
        intro u hu
        exact neg_le_neg (h5 u hu))
      t ht

  have h7 (t : ℝ) (ht : 0 ≤ t) : farSinLower t ≤ Real.sin t := by
    exact far_le_of_deriv_le d7 Real.hasDerivAt_sin
      (by norm_num [farSinLower])
      (by
        intro u hu
        exact h6 u hu)
      t ht

  have h8 (t : ℝ) (ht : 0 ≤ t) : Real.cos t ≤ farCosUpper t := by
    exact far_le_of_deriv_le Real.hasDerivAt_cos d8
      (by norm_num [farCosUpper])
      (by
        intro u hu
        exact neg_le_neg (h7 u hu))
      t ht

  have h9 (t : ℝ) (ht : 0 ≤ t) : Real.sin t ≤ farSinUpper t := by
    exact far_le_of_deriv_le Real.hasDerivAt_sin d9
      (by norm_num [farSinUpper])
      (by
        intro u hu
        exact h8 u hu)
      t ht

  have h10 (t : ℝ) (ht : 0 ≤ t) : farCosLower t ≤ Real.cos t := by
    exact far_le_of_deriv_le d10 Real.hasDerivAt_cos
      (by norm_num [farCosLower])
      (by
        intro u hu
        exact neg_le_neg (h9 u hu))
      t ht

  exact ⟨h10 x hx, h8 x hx, h7 x hx, h9 x hx⟩

private lemma far_exp_poly_le (x : ℝ) (hx : 0 ≤ x) :
    farExpLower x ≤ Real.exp x := by
  have h :
      (∑ k ∈ Finset.range 9, x ^ k / (Nat.factorial k : ℝ)) ≤
        Real.exp x := by
    apply Real.sum_le_exp_of_nonneg
    exact hx
  norm_num [Finset.sum_range_succ] at h
  dsimp [farExpLower]
  linarith only [h]

private lemma far_tan_lt_from_poly
    (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hc : 0 < farCosLower x)
    (hcross : farSinUpper x < a * farCosLower x) :
    Real.tan x < a := by
  rcases far_trig_poly_bounds x hx with ⟨hcl, _, _, hsu⟩
  have hcos : 0 < Real.cos x := lt_of_lt_of_le hc hcl
  rw [Real.tan_eq_sin_div_cos]
  apply (div_lt_iff₀ hcos).2
  calc
    Real.sin x ≤ farSinUpper x := hsu
    _ < a * farCosLower x := hcross
    _ ≤ a * Real.cos x := mul_le_mul_of_nonneg_left hcl ha

private lemma far_lt_arctan_from_poly
    (x a : ℝ) (hx : 0 ≤ x) (hxpi : x < Real.pi / 2)
    (ha : 0 ≤ a) (hc : 0 < farCosLower x)
    (hcross : farSinUpper x < a * farCosLower x) :
    x < Real.arctan a := by
  have ht : Real.tan x < a :=
    far_tan_lt_from_poly x a hx ha hc hcross
  have h := Real.arctan_strictMono ht
  have hxlo : -(Real.pi / 2) < x := by
    have hp := Real.pi_pos
    linarith
  rwa [Real.arctan_tan hxlo hxpi] at h

private lemma far_neg_log_cos_lt
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 < farCosLower x)
    (hprod : 1 < farExpLower y * farCosLower x) :
    -Real.log (Real.cos x) < y := by
  have hcl : farCosLower x ≤ Real.cos x :=
    (far_trig_poly_bounds x hx).1
  have hcos : 0 < Real.cos x := lt_of_lt_of_le hc hcl
  have he : farExpLower y ≤ Real.exp y := far_exp_poly_le y hy
  have hp : 1 < Real.exp y * Real.cos x := by
    exact lt_of_lt_of_le hprod
      (mul_le_mul he hcl (le_of_lt hc) (le_of_lt (Real.exp_pos y)))
  have hl : 0 < Real.log (Real.exp y * Real.cos x) :=
    Real.log_pos hp
  rw [Real.log_mul (ne_of_gt (Real.exp_pos y)) (ne_of_gt hcos),
    Real.log_exp] at hl
  linarith

/-- `artanh 0.3064 < 0.317`. -/
theorem far_artanh_bound : Real.artanh (3064 / 10000) < 317 / 1000 := by
  have he : farExpLower (634 / 1000) ≤ Real.exp (634 / 1000) :=
    far_exp_poly_le (634 / 1000) (by norm_num)
  have hexp :
      (1 + (3064 / 10000 : ℝ)) / (1 - 3064 / 10000) <
        Real.exp (634 / 1000) := by
    exact lt_of_lt_of_le (by norm_num [farExpLower]) he
  have hl :
      Real.log ((1 + (3064 / 10000 : ℝ)) / (1 - 3064 / 10000)) <
        634 / 1000 := by
    exact (Real.log_lt_iff_lt_exp (by norm_num)).2 hexp
  rw [Real.artanh_eq_half_log] <;> norm_num at * <;> linarith

/-- `arctan (4/3) > 0.927`. -/
theorem far_arctan_zero : 927 / 1000 < Real.arctan (4 / 3) := by
  apply far_lt_arctan_from_poly (927 / 1000) (4 / 3)
  · norm_num
  · linarith [Real.pi_gt_three]
  · norm_num
  · norm_num [farCosLower]
  · norm_num [farSinUpper, farCosLower]

/-- `arctan ((4/3) √0.85) > 0.88755`. -/
theorem far_arctan_end : 88755 / 100000 < Real.arctan ((4 / 3) * Real.sqrt (85 / 100)) := by
  have hsmall :
      (88755 / 100000 : ℝ) < Real.arctan (4917 / 4000) := by
    apply far_lt_arctan_from_poly (88755 / 100000) (4917 / 4000)
    · norm_num
    · linarith [Real.pi_gt_three]
    · norm_num
    · norm_num [farCosLower]
    · norm_num [farSinUpper, farCosLower]
  have hsqrt :
      (14751 / 16000 : ℝ) ≤ Real.sqrt (85 / 100) := by
    by_contra hn
    have hlt :
        Real.sqrt (85 / 100 : ℝ) < 14751 / 16000 :=
      lt_of_not_ge hn
    have hsq :=
      mul_self_lt_mul_self (Real.sqrt_nonneg (85 / 100 : ℝ)) hlt
    have hs :
        Real.sqrt (85 / 100 : ℝ) ^ 2 = 85 / 100 :=
      Real.sq_sqrt (by norm_num)
    nlinarith
  have harg :
      (4917 / 4000 : ℝ) ≤ (4 / 3) * Real.sqrt (85 / 100) := by
    linarith
  exact lt_of_lt_of_le hsmall (Real.arctan_strictMono.monotone harg)

/-- `arctan (4/3) ≤ 1`. -/
theorem far_arctan_le_one : Real.arctan (4 / 3) ≤ 1 := by
  rcases far_trig_poly_bounds 1 (by norm_num) with
    ⟨hcl, hcu, hsl, _⟩
  have hc : 0 < Real.cos 1 :=
    lt_of_lt_of_le (by norm_num [farCosLower]) hcl
  have ht : (4 / 3 : ℝ) ≤ Real.tan 1 := by
    rw [Real.tan_eq_sin_div_cos]
    apply (le_div_iff₀ hc).2
    norm_num [farSinLower, farCosUpper] at hsl hcu
    linarith
  calc
    Real.arctan (4 / 3) ≤ Real.arctan (Real.tan 1) :=
      Real.arctan_strictMono.monotone ht
    _ = 1 := Real.arctan_tan
      (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])

/-- `tan 1.1 < 2`. -/
theorem far_tan_bound : Real.tan (11 / 10) < 2 := by
  apply far_tan_lt_from_poly (11 / 10) 2
  · norm_num
  · norm_num
  · norm_num [farCosLower]
  · norm_num [farSinUpper, farCosLower]

/-- `-log cos(1.052 · 0.9) < 0.53738`. -/
theorem far_logcos_a : -Real.log (Real.cos (1052 / 1000 * (9 / 10))) < 53738 / 100000 := by
  apply far_neg_log_cos_lt
    (1052 / 1000 * (9 / 10)) (53738 / 100000)
  · norm_num
  · norm_num
  · norm_num [farCosLower]
  · norm_num [farExpLower, farCosLower]

/-- `-log cos(1.052 · 0.95) < 0.6147`. -/
theorem far_logcos_b : -Real.log (Real.cos (1052 / 1000 * (95 / 100))) < 6147 / 10000 := by
  apply far_neg_log_cos_lt
    (1052 / 1000 * (95 / 100)) (6147 / 10000)
  · norm_num
  · norm_num
  · norm_num [farCosLower]
  · norm_num [farExpLower, farCosLower]

/-- `-log cos(1.052) < 0.70152`. -/
theorem far_logcos_c : -Real.log (Real.cos (1052 / 1000)) < 70152 / 100000 := by
  apply far_neg_log_cos_lt (1052 / 1000) (70152 / 100000)
  · norm_num
  · norm_num
  · norm_num [farCosLower]
  · norm_num [farExpLower, farCosLower]

end Robinson.Proofs
