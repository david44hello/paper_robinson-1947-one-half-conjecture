/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Faber polynomials

Let `H(z) = 1/z + h(z)` with the Grunsky coefficients `β_{nm}`, in the variables
`z = 1/ζ`, `w = 1/ω`.
For every `m ≥ 1` there is a polynomial `F` with
`F(H(z)) = z^{-m} - m ∑_n β_{nm} z^n`.
-/

@[expose] public section

namespace Robinson.PlaneDegree

open Complex Metric Set Polynomial

/-- The Taylor coefficients of `1 + w * h w` provide the fixed coefficient data. -/
private noncomputable def faberCoefficient (h : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j (fun w : ℂ => 1 + w * h w) 0 / (j.factorial : ℂ)

/-- The constant Taylor coefficient is one. -/
private lemma faberCoefficient_zero (h : ℂ → ℂ) :
    faberCoefficient h 0 = 1 := by
  simp [faberCoefficient]

/-- The coefficient polynomials encode the dependence on the value of `H`. -/
private noncomputable def faberPhi (h : ℂ → ℂ) (j : ℕ) : ℂ[X] :=
  if j = 1 then C (faberCoefficient h j) - X else C (faberCoefficient h j)

/-- Evaluation of a coefficient polynomial gives the corresponding scalar coefficient. -/
private lemma faberPhi_eval (h : ℂ → ℂ) (j : ℕ) (q : ℂ) :
    (faberPhi h j).eval q =
      if j = 1 then faberCoefficient h j - q else faberCoefficient h j := by
  by_cases hj : j = 1 <;> simp [faberPhi, hj]

/-- The constant coefficient polynomial is one. -/
private lemma faberPhi_zero (h : ℂ → ℂ) :
    faberPhi h 0 = 1 := by
  simp [faberPhi, faberCoefficient_zero]

/-- The zeroth column of the Grunsky coefficients has zero sum. -/
private lemma faber_column_zero (β : ℕ → ℕ → ℂ)
    (h0 : ∀ n m : ℕ, n = 0 ∨ m = 0 → β n m = 0) (z : ℂ) :
    (∑' n : ℕ, β n 0 * z ^ n) = 0 := by
  have hcol : ∀ n : ℕ, β n 0 = 0 := fun n => h0 n 0 (Or.inr rfl)
  simp [hcol]

/-- A triangular recurrence with polynomial coefficients has polynomial solutions. -/
private lemma faber_polynomials_of_recurrence
    (q : ℂ → ℂ) (P : ℂ → Prop) (φ : ℕ → ℂ[X]) (T : ℕ → ℂ → ℂ)
    (hrec : ∀ k : ℕ, 1 ≤ k → ∀ z : ℂ, P z →
      T k z = -(k : ℂ) * (φ k).eval (q z) -
        ∑ j ∈ Finset.Ico 1 k, T j z * (φ (k - j)).eval (q z))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ F : ℂ[X], ∀ z : ℂ, P z → F.eval (q z) = T m z := by
  classical
  have hpoly : ∀ k : ℕ, 1 ≤ k →
      ∃ F : ℂ[X], ∀ z : ℂ, P z → F.eval (q z) = T k z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hex : ∀ j : ℕ, ∃ F : ℂ[X], ∀ z : ℂ, P z →
          (1 ≤ j ∧ j < k) → F.eval (q z) = T j z := by
        intro j
        by_cases hj : 1 ≤ j ∧ j < k
        · obtain ⟨F, hF⟩ := ih j hj.2 hj.1
          exact ⟨F, fun z hz _ => hF z hz⟩
        · exact ⟨0, fun z hz hj' => (hj hj').elim⟩
      choose F hF using hex
      refine ⟨C (-(k : ℂ)) * φ k -
        ∑ j ∈ Finset.Ico 1 k, F j * φ (k - j), ?_⟩
      intro z hz
      have heval :
          (∑ j ∈ Finset.Ico 1 k, F j * φ (k - j)).eval (q z) =
            ∑ j ∈ Finset.Ico 1 k, (F j * φ (k - j)).eval (q z) := by
        exact map_sum (Polynomial.evalRingHom (q z)) _ _
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, heval,
        hrec k hk z hz]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Polynomial.eval_mul, hF j z hz (Finset.mem_Ico.mp hj)]
  exact hpoly m hm

/-- Absolute convergence allows the double series to be summed by columns. -/
private lemma faber_sum_columns (β : ℕ → ℕ → ℂ) (z w : ℂ)
    (hs : Summable
      (fun nm : ℕ × ℕ => ‖β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2‖)) :
    Summable (fun m : ℕ => (∑' n : ℕ, β n m * z ^ n) * w ^ m) ∧
      (∑' nm : ℕ × ℕ, β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2) =
        ∑' m : ℕ, (∑' n : ℕ, β n m * z ^ n) * w ^ m := by
  have hs' : Summable
      (fun nm : ℕ × ℕ => β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2) :=
    hs.of_norm
  have hswap : Summable
      (fun mn : ℕ × ℕ => β mn.2 mn.1 * z ^ mn.2 * w ^ mn.1) :=
    hs'.prod_symm
  constructor
  · have houter : Summable
        (fun m : ℕ => ∑' n : ℕ, β n m * z ^ n * w ^ m) :=
      hswap.prod
    simpa only [tsum_mul_right] using houter
  · calc
      (∑' nm : ℕ × ℕ, β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2) =
          ∑' n : ℕ, ∑' m : ℕ, β n m * z ^ n * w ^ m :=
        hs'.tsum_prod
      _ = ∑' m : ℕ, ∑' n : ℕ, β n m * z ^ n * w ^ m :=
        hswap.tsum_comm
      _ = ∑' m : ℕ, (∑' n : ℕ, β n m * z ^ n) * w ^ m := by
        simp_rw [tsum_mul_right]

/-- The exponential quotient identity gives the factorized generating function. -/
private lemma faber_factorization
    (h H : ℂ → ℂ) (z w s : ℂ) (hw0 : w ≠ 0) (hzw : z ≠ w)
    (hwdef : H w = w⁻¹ + h w)
    (hexp : exp s = (H z - H w) / (z⁻¹ - w⁻¹)) :
    1 + w * h w - w * H z = (1 - w * z⁻¹) * exp s := by
  have hden : z⁻¹ - w⁻¹ ≠ 0 := by
    intro hzero
    apply hzw
    have heq : z⁻¹ = w⁻¹ := sub_eq_zero.mp hzero
    simpa only [inv_inv] using congrArg (fun v : ℂ => v⁻¹) heq
  have hexp' : exp s * (z⁻¹ - w⁻¹) = H z - H w :=
    (eq_div_iff hden).mp hexp
  have hleft : 1 + w * h w - w * H z = -w * (H z - H w) := by
    rw [hwdef]
    calc
      1 + w * h w - w * H z =
          w * w⁻¹ + w * h w - w * H z := by
        rw [mul_inv_cancel₀ hw0]
      _ = -w * (H z - (w⁻¹ + h w)) := by ring
  have hfactor : 1 - w * z⁻¹ = -w * (z⁻¹ - w⁻¹) := by
    calc
      1 - w * z⁻¹ = w * w⁻¹ - w * z⁻¹ := by
        rw [mul_inv_cancel₀ hw0]
      _ = -w * (z⁻¹ - w⁻¹) := by ring
  calc
    1 + w * h w - w * H z = -w * (H z - H w) := hleft
    _ = -w * (exp s * (z⁻¹ - w⁻¹)) := by rw [hexp']
    _ = (1 - w * z⁻¹) * exp s := by rw [hfactor]; ring

/-- A function that is the sum of a power series near `0` is analytic, and its derivatives at `0` are given by the
coefficients. -/
private lemma derivatives_of_hasSum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hc : ∀ᶠ w in nhds (0 : ℂ), HasSum (fun n : ℕ => c n * w ^ n) (f w)) :
    AnalyticAt ℂ f 0 ∧ ∀ n : ℕ, iteratedDeriv n f 0 = (n.factorial : ℂ) * c n := by
  have h1 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hc] with w hw
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hw
  have h2 : AnalyticAt ℂ f 0 := h1.analyticAt
  refine ⟨h2, fun n => ?_⟩
  have h3 := h1.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have h4 := congrArg (fun p => p.coeff n) h3
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h4
  have h5 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [h4]
  field_simp

/-- A local scalar power-series factorization gives the Faber coefficient recurrence. -/
private lemma faber_recurrence_of_local_series
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h (ball 0 1))
    (a : ℕ → ℂ) (ha0 : a 0 = 0) (q b : ℂ)
    (r : ℝ) (hr : 0 < r)
    (hs : ∀ w ∈ ball (0 : ℂ) r, Summable (fun m : ℕ => a m * w ^ m))
    (heq : ∀ w ∈ ball (0 : ℂ) r,
      1 + w * h w - w * q =
        (1 - w * b) * exp (∑' m : ℕ, a m * w ^ m))
    (k : ℕ) (hk : 1 ≤ k) :
    b ^ k - (k : ℂ) * a k =
      -(k : ℂ) * (faberPhi h k).eval q -
        ∑ j ∈ Finset.Ico 1 k,
          (b ^ j - (j : ℂ) * a j) * (faberPhi h (k - j)).eval q := by
  set v : ℂ → ℂ := fun w => 1 + w * h w - w * q with hv
  set A : ℂ → ℂ := fun w => ∑' m : ℕ, a m * w ^ m with hA
  have hball : ball (0 : ℂ) r ∈ nhds (0 : ℂ) := ball_mem_nhds _ hr
  have hAs := derivatives_of_hasSum (f := A) (c := a) (by
    filter_upwards [hball] with w hw
    exact (hs w hw).hasSum)
  have hh0 : AnalyticAt ℂ h 0 := hh.analyticAt (ball_mem_nhds _ one_pos)
  have hu : AnalyticAt ℂ (fun w : ℂ => 1 + w * h w) 0 :=
    analyticAt_const.add (analyticAt_id.mul hh0)
  have hvs := derivatives_of_hasSum (f := v) (c := fun j => (faberPhi h j).eval q) (by
    have h1 := hasFPowerSeriesAt_iff.1 hu.hasFPowerSeriesAt
    filter_upwards [h1] with w hw
    have h2 : HasSum (fun n : ℕ => (if n = 1 then q else 0) * w ^ n) (q * w) := by
      have h3 := hasSum_single (f := fun n : ℕ => (if n = 1 then q else 0) * w ^ n) 1
        (by intro n hn; simp [hn])
      simpa using h3
    have h3 := hw.sub h2
    simp only [zero_add] at h3
    convert h3 using 1
    · funext n
      rw [faberPhi_eval]
      simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, faberCoefficient]
      split_ifs with hn <;> ring
    · simp only [hv]
      ring)
  have hgeo := derivatives_of_hasSum (f := fun w : ℂ => b * (1 - w * b)⁻¹)
    (c := fun n => b ^ (n + 1)) (by
      have hcont : ContinuousAt (fun w : ℂ => ‖w * b‖) 0 := by fun_prop
      have h1 : ∀ᶠ w in nhds (0 : ℂ), ‖w * b‖ < 1 :=
        hcont.eventually_lt continuousAt_const (by simp)
      filter_upwards [h1] with w hw
      convert (hasSum_geometric_of_norm_lt_one hw).mul_left b using 1
      funext n
      rw [mul_pow]
      ring)
  set L : ℂ → ℂ := fun w => deriv A w - b * (1 - w * b)⁻¹ with hL
  have hLa : AnalyticAt ℂ L 0 := hAs.1.deriv.sub hgeo.1
  have hder : deriv v =ᶠ[nhds 0] L * v := by
    have hcont : ContinuousAt (fun w : ℂ => 1 - w * b) 0 := by fun_prop
    have h1 : ∀ᶠ w in nhds (0 : ℂ), 1 - w * b ≠ 0 := hcont.eventually_ne (by simp)
    filter_upwards [hball, h1, hAs.1.eventually_analyticAt] with w hw hw1 hwA
    have e : v =ᶠ[nhds w] fun x => (1 - x * b) * exp (A x) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx
      exact heq x hx
    have h2 : HasDerivAt (fun x : ℂ => 1 - x * b) (-b) w := by
      simpa using ((hasDerivAt_id w).mul_const b).const_sub 1
    have h3 := h2.mul hwA.differentiableAt.hasDerivAt.cexp
    have h4 : deriv (fun x => (1 - x * b) * exp (A x)) w =
        -b * exp (A w) + (1 - w * b) * (exp (A w) * deriv A w) := h3.deriv
    rw [e.deriv_eq, h4, Pi.mul_apply, e.eq_of_nhds]
    have h5 : (1 - w * b) * (1 - w * b)⁻¹ = 1 := mul_inv_cancel₀ hw1
    simp only [hL]
    linear_combination b * exp (A w) * h5
  have hLc : ∀ i : ℕ, iteratedDeriv i L 0 =
      (i.factorial : ℂ) * (((i : ℂ) + 1) * a (i + 1) - b ^ (i + 1)) := by
    intro i
    have h1 : iteratedDeriv i L 0 = iteratedDeriv i (deriv A) 0 -
        iteratedDeriv i (fun w : ℂ => b * (1 - w * b)⁻¹) 0 :=
      iteratedDeriv_fun_sub hAs.1.deriv.contDiffAt hgeo.1.contDiffAt
    rw [h1, ← iteratedDeriv_succ', hAs.2 (i + 1), hgeo.2 i, Nat.factorial_succ]
    push_cast
    ring
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have e1 : iteratedDeriv (n + 1) v 0 = iteratedDeriv n (L * v) 0 := by
    rw [iteratedDeriv_succ']
    exact hder.iteratedDeriv_eq n
  rw [iteratedDeriv_mul hLa.contDiffAt hvs.1.contDiffAt] at e1
  simp only [hLc, hvs.2] at e1
  have e2 : ((n : ℂ) + 1) * (faberPhi h (n + 1)).eval q =
      ∑ i ∈ Finset.range (n + 1),
        (((i : ℂ) + 1) * a (i + 1) - b ^ (i + 1)) * (faberPhi h (n - i)).eval q := by
    have h0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    refine mul_left_cancel₀ h0 ?_
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (e1.trans (Finset.sum_congr rfl fun i hi => ?_))
    · rw [Nat.factorial_succ]
      push_cast
      ring
    · have h1 : ((n.choose i : ℕ) : ℂ) * i.factorial * (n - i).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      rw [← h1]
      ring
  rw [Finset.sum_range_succ, Nat.sub_self, faberPhi_zero, eval_one, mul_one] at e2
  rw [Finset.sum_Ico_eq_sum_range]
  have e3 : ∑ i ∈ Finset.range (n + 1 - 1),
        (b ^ (1 + i) - ((1 + i : ℕ) : ℂ) * a (1 + i)) *
          (faberPhi h (n + 1 - (1 + i))).eval q =
      -∑ i ∈ Finset.range n,
        (((i : ℂ) + 1) * a (i + 1) - b ^ (i + 1)) * (faberPhi h (n - i)).eval q := by
    rw [← Finset.sum_neg_distrib, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n + 1 - (1 + i) = n - i by omega, add_comm 1 i]
    push_cast
    ring
  rw [e3]
  push_cast
  linear_combination e2

/-- The analytic generating-function identity gives the triangular coefficient recurrence. -/
private lemma faber_recurrence
    (h H : ℂ → ℂ) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hdef : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z = z⁻¹ + h z)
    (β : ℕ → ℕ → ℂ)
    (h0 : ∀ n m : ℕ, n = 0 ∨ m = 0 → β n m = 0)
    (hβ : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      z ≠ 0 → w ≠ 0 → z ≠ w →
      Summable (fun nm : ℕ × ℕ => ‖β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2‖) ∧
        exp (∑' nm : ℕ × ℕ, β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2) =
          (H z - H w) / (z⁻¹ - w⁻¹))
    (k : ℕ) (hk : 1 ≤ k) (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    z⁻¹ ^ k - k * ∑' n : ℕ, β n k * z ^ n =
      -(k : ℂ) * (faberPhi h k).eval (H z) -
        ∑ j ∈ Finset.Ico 1 k,
          (z⁻¹ ^ j - j * ∑' n : ℕ, β n j * z ^ n) *
            (faberPhi h (k - j)).eval (H z) := by
  let a : ℕ → ℂ := fun m => ∑' n : ℕ, β n m * z ^ n
  have ha0 : a 0 = 0 := faber_column_zero β h0 z
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzero : ∀ m : ℕ, a m * (0 : ℂ) ^ m = 0 := by
    intro m
    cases m with
    | zero => simpa only [pow_zero, mul_one] using ha0
    | succ m => simp
  have hinner : ∀ w ∈ ball (0 : ℂ) ‖z‖,
      w ∈ ball (0 : ℂ) 1 ∧ z ≠ w := by
    intro w hw
    have hw' : ‖w‖ < ‖z‖ := mem_ball_zero_iff.mp hw
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    refine ⟨mem_ball_zero_iff.mpr (lt_trans hw' hz'), ?_⟩
    intro hzw
    subst w
    exact (lt_irrefl _) hw'
  have hsum : ∀ w ∈ ball (0 : ℂ) ‖z‖,
      Summable (fun m : ℕ => a m * w ^ m) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      simpa only [hzero] using
        (summable_zero : Summable (fun _ : ℕ => (0 : ℂ)))
    · obtain ⟨hw1, hzw⟩ := hinner w hw
      exact (faber_sum_columns β z w (hβ z hz w hw1 hz0 hw0 hzw).1).1
  have hgen : ∀ w ∈ ball (0 : ℂ) ‖z‖,
      1 + w * h w - w * H z =
        (1 - w * z⁻¹) * exp (∑' m : ℕ, a m * w ^ m) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      simp [hzero]
    · obtain ⟨hw1, hzw⟩ := hinner w hw
      obtain ⟨hs, hexp⟩ := hβ z hz w hw1 hz0 hw0 hzw
      have he := faber_factorization h H z w _ hw0 hzw (hdef w hw1 hw0) hexp
      rw [(faber_sum_columns β z w hs).2] at he
      exact he
  exact faber_recurrence_of_local_series h hh a ha0 (H z) z⁻¹ ‖z‖ hzpos
    hsum hgen k hk

/-- The existence of the Faber polynomials. -/
theorem exists_faber (h H : ℂ → ℂ) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hdef : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z = z⁻¹ + h z) (β : ℕ → ℕ → ℂ)
    (h0 : ∀ n m : ℕ, n = 0 ∨ m = 0 → β n m = 0)
    (hβ : ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      z ≠ 0 → w ≠ 0 → z ≠ w →
      Summable (fun nm : ℕ × ℕ => ‖β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2‖) ∧
        exp (∑' nm : ℕ × ℕ, β nm.1 nm.2 * z ^ nm.1 * w ^ nm.2) =
          (H z - H w) / (z⁻¹ - w⁻¹))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ F : ℂ[X], ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      F.eval (H z) = z⁻¹ ^ m - m * ∑' n : ℕ, β n m * z ^ n := by
  obtain ⟨F, hF⟩ :=
    faber_polynomials_of_recurrence H
      (fun z : ℂ => z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0)
      (faberPhi h)
      (fun k z => z⁻¹ ^ k - k * ∑' n : ℕ, β n k * z ^ n)
      (by
        intro k hk z hz
        exact faber_recurrence h H hh hdef β h0 hβ k hk z hz.1 hz.2)
      m hm
  exact ⟨F, fun z hz hz0 => hF z ⟨hz, hz0⟩⟩

end Robinson.PlaneDegree
