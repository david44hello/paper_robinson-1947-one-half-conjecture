/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Exterior
public import Robinson.PlaneDegree.InjectiveDeriv
public import Robinson.PlaneDegree.PolynomialArea
public import Robinson.PlaneDegree.DiscIntegral
public import Robinson.PlaneDegree.Faber

/-!
# The area theorem and the strong Grunsky inequality
-/

@[expose] public section

namespace Robinson.PlaneDegree

open Complex Metric MeasureTheory Set Polynomial
open ComplexConjugate

/-- The inequality between coefficients: if `P(H(z)) = ∑ λ_j z^{-j} + ∑ c_n z^n`, then
`∑ n |c_n|² ≤ ∑ j |λ_j|²`. -/
theorem coefficient_inequality {h H : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hdef : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z = z⁻¹ + h z) (hHi : InjOn H (ball 0 1 \ {0}))
    (P : ℂ[X]) (M : ℕ) (lam c : ℕ → ℂ)
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun n : ℕ => c n * z ^ n))
    (hP : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      P.eval (H z) = (∑ j ∈ Finset.range M, lam j * z⁻¹ ^ j) + ∑' n : ℕ, c n * z ^ n) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2 ≤ ∑ j ∈ Finset.range M, (j : ℝ) * ‖lam j‖ ^ 2 := by
  set k : ℂ → ℂ := fun z => ∑' n : ℕ, c n * z ^ n with hkdef
  have hc : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ => c n * z ^ n) (k z) :=
    fun z hz => (hsum z hz).hasSum
  have hk : DifferentiableOn ℂ k (ball 0 1) := differentiableOn_of_hasSum k c hc
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hH : DifferentiableOn ℂ H (ball 0 1 \ {0}) := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => z⁻¹ + h z) (ball 0 1 \ {0}) :=
      (differentiableOn_inv.mono fun z hz => hz.2).add (hh.mono sdiff_subset)
    exact h1.congr fun z hz => hdef z hz.1 hz.2
  have hHd : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, deriv H z ≠ 0 := fun z hz =>
    OAI.StrictInverseFirstPower.deriv_ne_zero_of_injOn hopen hz hHi hH
  have key : ∀ r : ℝ, 0 < r → r < 1 → ∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2 * r ^ (2 * n) ≤
      ∑ j ∈ Finset.range M, (j : ℝ) * (‖lam j‖ ^ 2 / r ^ (2 * j)) := by
    intro r hr hr1
    have h1 := disc_integral_ge k c hc r hr.le hr1 N
    have h2 := polynomial_area hh hH hdef hHd hHi P M lam k hk hP hr hr1
    rw [disc_integral_polynomial M (fun j => conj (lam j) / (r : ℂ) ^ (2 * j)) r hr.le] at h2
    refine (le_of_mul_le_mul_left (h1.trans h2) Real.pi_pos).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : ‖conj (lam j) / (r : ℂ) ^ (2 * j)‖ = ‖lam j‖ / r ^ (2 * j) := by
      rw [norm_div, Complex.norm_conj, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [h3]
    field_simp
  have hl : Filter.Tendsto (fun r : ℝ => ∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2 * r ^ (2 * n))
      (nhdsWithin 1 (Iio 1)) (nhds (∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2)) := by
    have h1 : Continuous fun r : ℝ => ∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2 * r ^ (2 * n) := by
      fun_prop
    simpa using (h1.tendsto 1).mono_left nhdsWithin_le_nhds
  have hr : Filter.Tendsto (fun r : ℝ => ∑ j ∈ Finset.range M, (j : ℝ) * (‖lam j‖ ^ 2 / r ^ (2 * j)))
      (nhdsWithin 1 (Iio 1)) (nhds (∑ j ∈ Finset.range M, (j : ℝ) * ‖lam j‖ ^ 2)) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine tendsto_finsetSum _ fun j _ => Filter.Tendsto.const_mul _ ?_
    have h1 : Filter.Tendsto (fun r : ℝ => r ^ (2 * j)) (nhds 1) (nhds 1) := by
      simpa using (continuous_pow (M := ℝ) (2 * j)).tendsto 1
    have h2 : Filter.Tendsto (fun r : ℝ => ‖lam j‖ ^ 2 / r ^ (2 * j)) (nhds 1)
        (nhds (‖lam j‖ ^ 2 / 1)) := tendsto_const_nhds.div h1 one_ne_zero
    rwa [div_one] at h2
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact key r hr.1 hr.2

/-- **The area theorem** of Gronwall. -/
theorem area_theorem : AreaTheorem := by
  intro g b hg hgi hs
  have hinv : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → 1 < ‖z⁻¹‖ := by
    intro z hz hz0
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 (mem_ball_zero_iff.1 hz)
  have hsz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → HasSum (fun n : ℕ => b n * z ^ n) (g z⁻¹ - z⁻¹) := by
    intro z hz hz0
    simpa [inv_pow] using hs z⁻¹ (hinv z hz hz0)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ => b n * z ^ n := by
    intro z hz
    by_cases hz0 : z = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      rw [hz0, zero_pow (by simpa using hn), mul_zero]
    · exact (hsz z hz hz0).summable
  have hle : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖b n‖ ^ 2 ≤ 1 := by
    intro N
    have h1 := coefficient_inequality (h := fun z => ∑' n : ℕ, b n * z ^ n) (H := fun z => g z⁻¹)
      (differentiableOn_of_hasSum _ b fun z hz => (hsum z hz).hasSum)
      (fun z hz hz0 => by rw [(hsz z hz hz0).tsum_eq]; ring)
      (fun z hz w hw e => inv_injective (hgi (hinv z hz.1 hz.2) (hinv w hw.1 hw.2) e))
      X 2 (fun j => if j = 1 then 1 else 0) b hsum
      (fun z hz hz0 => by
        rw [(hsz z hz hz0).tsum_eq]
        simp [Finset.sum_range_succ]) N
    simpa [Finset.sum_range_succ] using h1
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * ‖b n‖ ^ 2 := fun n => by positivity
  exact ⟨summable_of_sum_range_le hnn hle, Real.tsum_le_of_sum_range_le hnn hle⟩

/-- **The strong Grunsky inequality.** -/
theorem strong_grunsky_inequality : StrongGrunskyInequality := by
  intro G b₀ β hG hGi hlim h0 hβ N x y
  have hinv : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → 1 < ‖z⁻¹‖ := by
    intro z hz hz0
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 (mem_ball_zero_iff.1 hz)
  set H : ℂ → ℂ := fun z => G z⁻¹ with hHdef
  set h : ℂ → ℂ := Function.update (fun z => H z - z⁻¹) 0 b₀ with hhdef
  have hh : DifferentiableOn ℂ h (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds (0 : ℂ) one_pos)).1 ⟨?_, ?_⟩
    · have h1 : DifferentiableOn ℂ (fun z : ℂ => H z - z⁻¹) (ball 0 1 \ {0}) := by
        have h2 : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (ball 0 1 \ {0}) :=
          differentiableOn_inv.mono fun z hz => hz.2
        exact (hG.comp h2 fun z hz => hinv z hz.1 hz.2).sub h2
      exact h1.congr fun z hz => Function.update_of_ne hz.2 _ _
    · rw [hhdef, continuousAt_update_same]
      exact hlim.comp Filter.tendsto_inv₀_nhdsNE_zero
  have hdef : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z = z⁻¹ + h z := by
    intro z _ hz0
    rw [hhdef, Function.update_of_ne hz0]
    ring
  have hHi : InjOn H (ball 0 1 \ {0}) := fun z hz w hw e =>
    inv_injective (hGi (hinv z hz.1 hz.2) (hinv w hw.1 hw.2) e)
  have hβ' : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, z ≠ 0 → w ≠ 0 → z ≠ w →
      Summable (fun nm : ℕ × ℕ => ‖β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2‖) ∧
        exp (∑' nm : ℕ × ℕ, β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2) = (H z - H w) / (z⁻¹ - w⁻¹) := by
    intro z hz w hw hz0 hw0 hzw
    simpa only [inv_inv] using
      hβ z⁻¹ w⁻¹ (hinv z hz hz0) (hinv w hw hw0) fun e => hzw (inv_injective e)
  have hF := fun (m : ℕ) (hm : 1 ≤ m) => exists_faber h H hh hdef β h0 hβ' m hm
  choose! F hF using hF
  -- for each fixed `m` the series over `n` converges
  have hcol : ∀ (m : ℕ), ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ => β n m * z ^ n := by
    intro m z hz
    by_cases hz0 : z = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      rw [hz0, zero_pow (by simpa using hn), mul_zero]
    · have hw0 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
      have hw : z / 2 ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_div, Complex.norm_ofNat]
        linarith [norm_nonneg z]
      have hzw : z ≠ z / 2 := by
        intro e
        apply hz0
        linear_combination 2 * e
      have h1 := (hβ' z hz (z / 2) hw hz0 hw0 hzw).1.comp_injective
        (i := fun n : ℕ => (n, m)) fun a b e => (Prod.mk.inj e).1
      have h2 := h1.of_norm.mul_right (((z / 2) ^ m)⁻¹)
      refine h2.congr fun n => ?_
      have : (z / 2) ^ m ≠ 0 := pow_ne_zero _ hw0
      simp only [Function.comp_apply]
      field_simp
  set s : ℕ → ℂ := fun m => ((Real.sqrt m : ℝ) : ℂ) with hsdef
  have hs2 : ∀ m, s m * s m = m := by
    intro m
    simp only [hsdef]
    rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m), ofReal_natCast]
  have hs0 : ∀ m, m ≠ 0 → s m ≠ 0 := by
    intro m hm h1
    have h2 := hs2 m
    rw [h1, mul_zero] at h2
    exact hm (by exact_mod_cast h2.symm)
  set lam : ℕ → ℂ := fun m => y m / s m with hlam
  set c : ℕ → ℂ := fun n => -∑ m ∈ Finset.range N, s m * y m * β n m with hcdef
  have hterm : ∀ z ∈ ball (0 : ℂ) 1, ∀ n, c n * z ^ n =
      -∑ m ∈ Finset.range N, s m * y m * (β n m * z ^ n) := by
    intro z _ n
    simp only [hcdef]
    rw [neg_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ => c n * z ^ n := by
    intro z hz
    simp only [hterm z hz]
    exact (summable_sum fun m _ => (hcol m z hz).mul_left _).neg
  have hP : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      (∑ m ∈ Finset.range N, C (lam m) * F m).eval (H z) =
        (∑ m ∈ Finset.range N, lam m * z⁻¹ ^ m) + ∑' n : ℕ, c n * z ^ n := by
    intro z hz hz0
    simp only [hterm z hz]
    rw [tsum_neg, Summable.tsum_finsetSum fun m _ => (hcol m z hz).mul_left _, eval_finsetSum,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_mul, eval_C, tsum_mul_left]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp [hlam, hsdef]
    · rw [hF m hm z hz hz0]
      have h1 := hs0 m (by omega)
      simp only [hlam]
      rw [← hs2 m]
      field_simp
  have hmain := coefficient_inequality hh hdef hHi _ N lam c hsum hP N
  have hlamle : ∑ m ∈ Finset.range N, (m : ℝ) * ‖lam m‖ ^ 2 ≤ ∑ m ∈ Finset.range N, ‖y m‖ ^ 2 := by
    refine Finset.sum_le_sum fun m _ => ?_
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    · have h1 : (0 : ℝ) < m := by exact_mod_cast hm
      have h2 : ‖s m‖ ^ 2 = m := by
        simp only [hsdef]
        rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1.le]
      simp only [hlam]
      rw [norm_div, div_pow, h2]
      field_simp
      exact le_rfl
  have hexp : ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, x n * Cmat β n m * y m =
      -∑ n ∈ Finset.range N, x n * (s n * c n) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hcdef]
    rw [mul_neg, mul_neg, neg_neg, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ((Real.sqrt ((n : ℝ) * m) : ℝ) : ℂ) = s n * s m := by
      simp only [hsdef]
      rw [Real.sqrt_mul (Nat.cast_nonneg n), ofReal_mul]
    simp only [Cmat]
    rw [h1]
    ring
  rw [hexp, norm_neg]
  calc ‖∑ n ∈ Finset.range N, x n * (s n * c n)‖
      ≤ ∑ n ∈ Finset.range N, ‖x n‖ * ‖s n * c n‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (norm_mul _ _).le)
    _ ≤ Real.sqrt (∑ n ∈ Finset.range N, ‖x n‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.range N, ‖s n * c n‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        refine le_trans (le_of_eq ?_) (hmain.trans hlamle)
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [hsdef]
        rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (Nat.cast_nonneg n)]

end Robinson.PlaneDegree
