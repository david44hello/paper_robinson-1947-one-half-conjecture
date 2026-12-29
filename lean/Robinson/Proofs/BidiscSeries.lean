/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.OtherFacts

/-!
# The power series of a holomorphic function on the bidisc

A function that is continuous on the bidisc and holomorphic in each variable is the sum of a double power
series that converges absolutely on the whole bidisc. The proof uses the Cauchy formula in one variable.
-/

@[expose] public section

namespace Robinson.Proofs

open Robinson Complex Metric Filter Topology

/-- Assemble two one-variable expansions once absolute summability is known. -/
private lemma bidisc_series_value
    (L : ℂ × ℂ → ℂ) (A : ℕ → ℂ → ℂ) (c : ℕ → ℕ → ℂ) (s t : ℂ)
    (habs : Summable (fun nm : ℕ × ℕ =>
      ‖c nm.1 nm.2 * s ^ nm.1 * t ^ nm.2‖))
    (hs : HasSum (fun n : ℕ => A n t * s ^ n) (L (s, t)))
    (ht : ∀ n : ℕ, HasSum (fun m : ℕ => c n m * t ^ m) (A n t)) :
    L (s, t) = ∑' nm : ℕ × ℕ, c nm.1 nm.2 * s ^ nm.1 * t ^ nm.2 := by
  have hsum : Summable (fun nm : ℕ × ℕ =>
      c nm.1 nm.2 * s ^ nm.1 * t ^ nm.2) := habs.of_norm
  calc
    L (s, t) = ∑' n : ℕ, A n t * s ^ n := hs.tsum_eq.symm
    _ = ∑' n : ℕ, ∑' m : ℕ, c n m * s ^ n * t ^ m := by
      apply tsum_congr
      intro n
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        ((ht n).mul_right (s ^ n)).tsum_eq.symm
    _ = ∑' nm : ℕ × ℕ, c nm.1 nm.2 * s ^ nm.1 * t ^ nm.2 := by
      first
      | exact hsum.tsum_prod.symm
      | exact hsum.tsum_prod

/-- Taylor expansion in the normalization used by `Robinson.coeff`. -/
private lemma coeff_hasSum_unit
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ => coeff f n * z ^ n) (f z) := by
  simpa [coeff, div_eq_mul_inv, smul_eq_mul,
    mul_assoc, mul_comm, mul_left_comm] using
    (Complex.hasSum_taylorSeries_on_ball hf hz)

/-- The scalar Cauchy coefficient formula on a smaller concentric circle. -/
private lemma coeff_eq_circleIntegral
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    coeff f n =
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        circleIntegral (fun s => (s ^ (n + 1))⁻¹ * f s) 0 r := by
  have hclosure : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) 1 :=
    (closure_minimal
      (ball_subset_closedBall :
        ball (0 : ℂ) r ⊆ closedBall (0 : ℂ) r)
      isClosed_closedBall).trans (closedBall_subset_ball hr1)
  have hfc : DiffContOnCl ℂ f (ball (0 : ℂ) r) := by
    constructor <;>
      first
      | exact hf.mono (ball_subset_ball hr1.le)
      | exact hf.continuousOn.mono hclosure
      | exact hf.mono (interior_subset.trans (ball_subset_ball hr1.le))
  have h :=
    DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr n hfc
  simp only [sub_zero, one_div, smul_eq_mul, nsmul_eq_mul] at h
  have hcancel :
      (2 * (Real.pi : ℂ) * I)⁻¹ *
          (2 * (Real.pi : ℂ) * I / (n.factorial : ℂ)) =
        (n.factorial : ℂ)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  change iteratedDeriv n f 0 / (n.factorial : ℂ) = _
  rw [h, ← mul_assoc, hcancel]
  simp only [div_eq_mul_inv, mul_comm]

/-- Cauchy's estimate gives a uniform parameter-derivative bound near any point
of the unit disc, simultaneously for all points of the fixed integration circle. -/
private lemma bidisc_parameter_deriv_bound
    (L : ℂ × ℂ → ℂ)
    (hL : ContinuousOn L (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    (ht : ∀ s ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun t => L (s, t)) (ball (0 : ℂ) 1))
    (r : ℝ) (hr1 : r < 1)
    (t0 : ℂ) (ht0 : t0 ∈ ball (0 : ℂ) 1) :
    ∃ ε : ℝ, 0 < ε ∧ ball t0 ε ⊆ ball (0 : ℂ) 1 ∧
      ∃ C : ℝ, ∀ s ∈ sphere (0 : ℂ) r, ∀ t ∈ ball t0 ε,
        ‖deriv (fun τ => L (s, τ)) t‖ ≤ C := by
  have ht0n : ‖t0‖ < (1 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using ht0
  let ε : ℝ := (1 - ‖t0‖) / 4
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have houter : closedBall t0 (2 * ε) ⊆ ball (0 : ℂ) 1 := by
    intro τ hτ
    have hτd : dist τ t0 ≤ 2 * ε := mem_closedBall.mp hτ
    have htriangle : ‖τ‖ ≤ dist τ t0 + ‖t0‖ := by
      simpa only [dist_zero_right] using dist_triangle τ t0 (0 : ℂ)
    apply mem_ball.mpr
    rw [dist_zero_right]
    dsimp [ε] at hτd
    linarith
  have hball : ball t0 ε ⊆ ball (0 : ℂ) 1 := by
    intro t htt
    apply houter
    apply mem_closedBall.mpr
    have htd : dist t t0 < ε := mem_ball.mp htt
    linarith
  have hsub :
      sphere (0 : ℂ) r ×ˢ closedBall t0 (2 * ε) ⊆
        ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by
    intro p hp
    exact ⟨(closedBall_subset_ball hr1) (sphere_subset_closedBall hp.1),
      houter hp.2⟩
  have hcompact :
      IsCompact (sphere (0 : ℂ) r ×ˢ closedBall t0 (2 * ε)) :=
    (isCompact_sphere (0 : ℂ) r).prod (isCompact_closedBall t0 (2 * ε))
  obtain ⟨B, hB⟩ :=
    hcompact.exists_bound_of_continuousOn (hL.mono hsub)
  refine ⟨ε, hε, hball, B / ε, ?_⟩
  intro s hs t htt
  have hs1 : s ∈ ball (0 : ℂ) 1 :=
    (closedBall_subset_ball hr1) (sphere_subset_closedBall hs)
  have hsmall : closedBall t ε ⊆ closedBall t0 (2 * ε) := by
    intro τ hτ
    apply mem_closedBall.mpr
    have hτd : dist τ t ≤ ε := mem_closedBall.mp hτ
    have htd : dist t t0 < ε := mem_ball.mp htt
    calc
      dist τ t0 ≤ dist τ t + dist t t0 := dist_triangle τ t t0
      _ ≤ ε + ε := add_le_add hτd htd.le
      _ = 2 * ε := by ring
  have hclosure : closure (ball t ε) ⊆ ball (0 : ℂ) 1 :=
    (closure_minimal
      (ball_subset_closedBall : ball t ε ⊆ closedBall t ε)
      isClosed_closedBall).trans (hsmall.trans houter)
  have hfc : DiffContOnCl ℂ (fun τ => L (s, τ)) (ball t ε) := by
    constructor <;>
      first
      | exact (ht s hs1).mono
          (ball_subset_closedBall.trans (hsmall.trans houter))
      | exact (ht s hs1).continuousOn.mono hclosure
      | exact (ht s hs1).mono
          (interior_subset.trans
            (ball_subset_closedBall.trans (hsmall.trans houter)))
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε hfc
  intro τ hτ
  exact hB (s, τ) ⟨hs, hsmall (sphere_subset_closedBall hτ)⟩

/-- A parameter derivative is measurable in a second variable when the
nearby parameter slices are continuous in that variable. -/
private lemma measurable_parameter_deriv_of_continuous
    (f : ℂ → ℝ → ℂ) (g : ℝ → ℂ)
    (t0 : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hcont : ∀ t ∈ ball t0 ε, Continuous (f t))
    (hderiv : ∀ θ : ℝ, HasDerivAt (fun t => f t θ) (g θ) t0) :
    Measurable g := by
  classical
  let q : ℂ → ℝ → ℂ := fun h θ =>
    if t0 + h ∈ ball t0 ε then
      h⁻¹ * (f (t0 + h) θ - f t0 θ)
    else 0
  have hq (h : ℂ) : Measurable (q h) := by
    dsimp only [q]
    by_cases hh : t0 + h ∈ ball t0 ε
    · simp only [if_pos hh]
      exact (continuous_const.mul
        ((hcont (t0 + h) hh).sub
          (hcont t0 (mem_ball_self hε)))).measurable
    · simp only [if_neg hh]
      exact measurable_const
  have hnear : ∀ᶠ h : ℂ in 𝓝[≠] (0 : ℂ),
      t0 + h ∈ ball t0 ε := by
    have hadd : ContinuousAt (fun h : ℂ => t0 + h) 0 :=
      continuousAt_const.add continuousAt_id
    have hn : ∀ᶠ h : ℂ in 𝓝 (0 : ℂ),
        t0 + h ∈ ball t0 ε :=
      hadd (by
        simpa only [add_zero] using
          (isOpen_ball.mem_nhds (mem_ball_self hε : t0 ∈ ball t0 ε)))
    exact hn.filter_mono nhdsWithin_le_nhds
  have hlim (θ : ℝ) :
      Tendsto (fun h : ℂ => q h θ) (𝓝[≠] (0 : ℂ)) (𝓝 (g θ)) := by
    have hslope := (hderiv θ).tendsto_slope_zero
    simp only [smul_eq_mul] at hslope
    refine hslope.congr' ?_
    filter_upwards [hnear] with h hh
    simp only [q, if_pos hh]
  exact measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℂ)) hq
    (tendsto_pi_nhds.mpr hlim)

/-- The remaining local differentiation-under-the-circle-integral step.
Continuity supplies integrability; the uniform derivative bound supplies domination. -/
private lemma circleIntegral_differentiableAt_of_uniform_deriv_bound
    (L : ℂ × ℂ → ℂ) (k : ℂ → ℂ)
    (r : ℝ) (hr : 0 < r) (t0 : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hk : ContinuousOn k (sphere (0 : ℂ) r))
    (hL : ContinuousOn L (sphere (0 : ℂ) r ×ˢ ball t0 ε))
    (ht : ∀ s ∈ sphere (0 : ℂ) r,
      DifferentiableOn ℂ (fun t => L (s, t)) (ball t0 ε))
    (C : ℝ)
    (hC : ∀ s ∈ sphere (0 : ℂ) r, ∀ t ∈ ball t0 ε,
      ‖deriv (fun τ => L (s, τ)) t‖ ≤ C) :
    DifferentiableAt ℂ
      (fun t => circleIntegral (fun s => k s * L (s, t)) 0 r) t0 := by
  have ht0mem : t0 ∈ ball t0 ε := mem_ball_self hε
  have hcont (t : ℂ) (htt : t ∈ ball t0 ε) :
      ContinuousOn (fun s => k s * L (s, t)) (sphere (0 : ℂ) r) := by
    apply hk.mul
    exact hL.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, htt⟩)
  have hint (t : ℂ) (htt : t ∈ ball t0 ε) :
      CircleIntegrable (fun s => k s * L (s, t)) 0 r :=
    (hcont t htt).circleIntegrable hr.le
  have hderiv (s : ℂ) (hs : s ∈ sphere (0 : ℂ) r)
      (t : ℂ) (htt : t ∈ ball t0 ε) :
      HasDerivAt (fun τ => k s * L (s, τ))
        (k s * deriv (fun τ => L (s, τ)) t) t :=
    ((ht s hs).differentiableAt
      (isOpen_ball.mem_nhds htt)).hasDerivAt.const_mul (k s)
  obtain ⟨B, hB⟩ :=
    (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hk
  have hdom (s : ℂ) (hs : s ∈ sphere (0 : ℂ) r)
      (t : ℂ) (htt : t ∈ ball t0 ε) :
      ‖k s * deriv (fun τ => L (s, τ)) t‖ ≤ max B 0 * max C 0 := by
    rw [norm_mul]
    exact mul_le_mul
      ((hB s hs).trans (le_max_left B 0))
      ((hC s hs t htt).trans (le_max_left C 0))
      (norm_nonneg _) (le_max_right B 0)
  have hquot_cont (u : ℂ) (hu : t0 + u ∈ ball t0 ε) :
      ContinuousOn
        (fun s => u⁻¹ * (k s * L (s, t0 + u) - k s * L (s, t0)))
        (sphere (0 : ℂ) r) :=
    continuousOn_const.mul ((hcont (t0 + u) hu).sub (hcont t0 ht0mem))
  have hθmem (θ : ℝ) :
      circleMap (0 : ℂ) r θ ∈ sphere (0 : ℂ) r := by
    simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ)
  have hθcont (t : ℂ) (htt : t ∈ ball t0 ε) :
      Continuous (fun θ : ℝ =>
        k (circleMap (0 : ℂ) r θ) *
          L (circleMap (0 : ℂ) r θ, t)) := by
    exact (hcont t htt).comp_continuous
      (continuous_circleMap (0 : ℂ) r) hθmem
  have hθderiv_cont :
      Continuous (fun θ : ℝ => deriv (circleMap (0 : ℂ) r) θ) := by
    simp only [deriv_circleMap]
    fun_prop
  have hmeas :
      Measurable (fun θ : ℝ =>
        k (circleMap (0 : ℂ) r θ) *
          deriv (fun τ => L (circleMap (0 : ℂ) r θ, τ)) t0) := by
    exact measurable_parameter_deriv_of_continuous
      (fun t θ =>
        k (circleMap (0 : ℂ) r θ) *
          L (circleMap (0 : ℂ) r θ, t))
      (fun θ =>
        k (circleMap (0 : ℂ) r θ) *
          deriv (fun τ => L (circleMap (0 : ℂ) r θ, τ)) t0)
      t0 ε hε hθcont
      (fun θ => hderiv _ (hθmem θ) t0 ht0mem)
  have hθbound (θ : ℝ) (t : ℂ) (htt : t ∈ ball t0 ε) :
      ‖deriv (circleMap (0 : ℂ) r) θ •
        (k (circleMap (0 : ℂ) r θ) *
          deriv (fun τ => L (circleMap (0 : ℂ) r θ, τ)) t)‖ ≤
        |r| * (max B 0 * max C 0) := by
    calc
      _ = ‖deriv (circleMap (0 : ℂ) r) θ‖ *
          ‖k (circleMap (0 : ℂ) r θ) *
            deriv (fun τ => L (circleMap (0 : ℂ) r θ, τ)) t‖ :=
        norm_smul _ _
      _ ≤ ‖deriv (circleMap (0 : ℂ) r) θ‖ *
          (max B 0 * max C 0) :=
        mul_le_mul_of_nonneg_left
          (hdom _ (hθmem θ) t htt) (norm_nonneg _)
      _ = |r| * (max B 0 * max C 0) := by simp
  have hIntegral :
      HasDerivAt
        (fun t => circleIntegral (fun s => k s * L (s, t)) 0 r)
        (circleIntegral
          (fun s => k s * deriv (fun τ => L (s, τ)) t0) 0 r) t0 := by
    have hFmeas :
        ∀ᶠ t in 𝓝 t0,
          MeasureTheory.AEStronglyMeasurable
            (fun θ : ℝ =>
              deriv (circleMap (0 : ℂ) r) θ •
                (k (circleMap (0 : ℂ) r θ) *
                  L (circleMap (0 : ℂ) r θ, t)))
            (MeasureTheory.volume.restrict
              (Set.uIoc (0 : ℝ) (2 * Real.pi))) := by
      filter_upwards [isOpen_ball.mem_nhds ht0mem] with t htt
      exact (hθderiv_cont.smul (hθcont t htt)).aestronglyMeasurable
    have hangle :=
      intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t θ =>
          deriv (circleMap (0 : ℂ) r) θ •
            (k (circleMap (0 : ℂ) r θ) *
              L (circleMap (0 : ℂ) r θ, t)))
        (F' := fun t θ =>
          deriv (circleMap (0 : ℂ) r) θ •
            (k (circleMap (0 : ℂ) r θ) *
              deriv (fun τ => L (circleMap (0 : ℂ) r θ, τ)) t))
        (bound := fun _ : ℝ => |r| * (max B 0 * max C 0))
        (s := ball t0 ε)
        (isOpen_ball.mem_nhds ht0mem)
        hFmeas
        ((circleIntegrable_iff r).mp (hint t0 ht0mem))
        (hθderiv_cont.aestronglyMeasurable.smul
          hmeas.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun θ _ t htt => hθbound θ t htt)
        (continuous_const.intervalIntegrable (0 : ℝ) (2 * Real.pi))
        (Filter.Eventually.of_forall fun θ _ t htt =>
          (hderiv _ (hθmem θ) t htt).const_smul
            (deriv (circleMap (0 : ℂ) r) θ))
    exact hangle.2
  exact hIntegral.differentiableAt

/-- The Cauchy integral in `s` over the circle `|s| = r` depends holomorphically on the parameter `t`. -/
theorem circle_coeff_differentiableOn (L : ℂ × ℂ → ℂ) (hL : ContinuousOn L (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    (ht : ∀ s ∈ ball (0 : ℂ) 1, DifferentiableOn ℂ (fun t => L (s, t)) (ball (0 : ℂ) 1)) (r : ℝ) (hr : 0 < r)
    (hr1 : r < 1) (n : ℕ) :
    DifferentiableOn ℂ (fun t => circleIntegral (fun s => (s ^ (n + 1))⁻¹ * L (s, t)) 0 r) (ball (0 : ℂ) 1) := by
  intro t0 ht0
  obtain ⟨ε, hε, hball, C, hC⟩ :=
    bidisc_parameter_deriv_bound L hL ht r hr1 t0 ht0
  have hk : ContinuousOn (fun s : ℂ => (s ^ (n + 1))⁻¹)
      (sphere (0 : ℂ) r) := by
    intro s hs
    have hs0 : s ≠ 0 := by
      intro hs0
      have heq : (0 : ℝ) = r := by
        simpa only [hs0, dist_self] using (mem_sphere.mp hs)
      linarith
    have hpow : ContinuousAt (fun z : ℂ => z ^ (n + 1)) s :=
      continuousAt_id.pow (n + 1)
    exact (hpow.inv₀ (pow_ne_zero _ hs0)).continuousWithinAt
  refine (circleIntegral_differentiableAt_of_uniform_deriv_bound
    L (fun s => (s ^ (n + 1))⁻¹) r hr t0 ε hε hk ?_ ?_ C hC).differentiableWithinAt
  · apply hL.mono
    intro p hp
    exact ⟨(closedBall_subset_ball hr1) (sphere_subset_closedBall hp.1),
      hball hp.2⟩
  · intro s hs
    exact (ht s ((closedBall_subset_ball hr1)
      (sphere_subset_closedBall hs))).mono hball

/-- Holomorphic dependence of the first-variable Taylor coefficients. -/
private lemma bidisc_left_coeff_differentiableOn
    (L : ℂ × ℂ → ℂ)
    (hL : ContinuousOn L (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    (h1 : ∀ t ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun s => L (s, t)) (ball (0 : ℂ) 1))
    (h2 : ∀ s ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun t => L (s, t)) (ball (0 : ℂ) 1))
    (n : ℕ) :
    DifferentiableOn ℂ (fun t => coeff (fun s => L (s, t)) n)
      (ball (0 : ℂ) 1) := by
  have hint := circle_coeff_differentiableOn L hL h2
    (1 / 2 : ℝ) (by norm_num) (by norm_num) n
  have hscaled := hint.const_mul ((2 * (Real.pi : ℂ) * I)⁻¹)
  refine hscaled.congr ?_
  intro t ht
  have heq := coeff_eq_circleIntegral (fun s => L (s, t)) (h1 t ht)
    (1 / 2 : ℝ) (by norm_num) (by norm_num) n
  first
  | exact heq
  | exact heq.symm

/-- The one-variable Cauchy estimate in the normalization of `Robinson.coeff`. -/
private lemma coeff_norm_le_of_sphere_bound
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (C : ℝ) (hC : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖coeff f n‖ ≤ C / r ^ n := by
  have hclosure : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) 1 :=
    (closure_minimal
      (ball_subset_closedBall :
        ball (0 : ℂ) r ⊆ closedBall (0 : ℂ) r)
      isClosed_closedBall).trans (closedBall_subset_ball hr1)
  have hfc : DiffContOnCl ℂ f (ball (0 : ℂ) r) := by
    constructor <;>
      first
      | exact hf.mono (ball_subset_ball hr1.le)
      | exact hf.continuousOn.mono hclosure
      | exact hf.mono (interior_subset.trans (ball_subset_ball hr1.le))
  have hd :
      ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * C / r ^ n :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hfc hC
  have hfacpos : (0 : ℝ) < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hfacnorm : ‖(n.factorial : ℂ)‖ = (n.factorial : ℝ) := by
    simp
  change ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ C / r ^ n
  rw [norm_div, hfacnorm]
  apply (div_le_iff₀ hfacpos).2
  calc
    ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * C / r ^ n := hd
    _ = (C / r ^ n) * (n.factorial : ℝ) := by ring

/-- The double Cauchy estimate, with one common bound for all coefficients. -/
private lemma bidisc_coeff_uniform_bound
    (L : ℂ × ℂ → ℂ)
    (hL : ContinuousOn L (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    (h1 : ∀ t ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun s => L (s, t)) (ball (0 : ℂ) 1))
    (hA : ∀ n : ℕ,
      DifferentiableOn ℂ (fun t => coeff (fun s => L (s, t)) n)
        (ball (0 : ℂ) 1))
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ n m : ℕ,
        ‖coeff (fun t => coeff (fun s => L (s, t)) n) m‖ ≤
          M / r ^ n / r ^ m := by
  have hsub :
      closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r ⊆
        ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by
    intro p hp
    exact ⟨(closedBall_subset_ball hr1) hp.1,
      (closedBall_subset_ball hr1) hp.2⟩
  have hcompact :
      IsCompact (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (0 : ℂ) r).prod (isCompact_closedBall (0 : ℂ) r)
  obtain ⟨B, hB⟩ :=
    hcompact.exists_bound_of_continuousOn (hL.mono hsub)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro n m
  refine coeff_norm_le_of_sphere_bound
    (fun τ => coeff (fun s => L (s, τ)) n) (hA n)
    r hr hr1 (max B 0 / r ^ n) ?_ m
  intro τ hτ
  have hτc : τ ∈ closedBall (0 : ℂ) r :=
    sphere_subset_closedBall hτ
  have hτ1 : τ ∈ ball (0 : ℂ) 1 :=
    (closedBall_subset_ball hr1) hτc
  refine coeff_norm_le_of_sphere_bound
    (fun s => L (s, τ)) (h1 τ hτ1)
    r hr hr1 (max B 0) ?_ n
  intro z hz
  exact (hB (z, τ) ⟨sphere_subset_closedBall hz, hτc⟩).trans
    (le_max_left B 0)

/-- A product of two nonnegative geometric series is summable. -/
private lemma geometric_product_summable
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Summable (fun nm : ℕ × ℕ => a ^ nm.1 * b ^ nm.2) := by
  have ha : Summable (fun n : ℕ => a ^ n) :=
    summable_geometric_of_lt_one ha0 ha1
  have hb : Summable (fun m : ℕ => b ^ m) :=
    summable_geometric_of_lt_one hb0 hb1
  first
  | exact ha.mul hb
  | exact ha.mul_of_nonneg hb
      (fun n => pow_nonneg ha0 n) (fun m => pow_nonneg hb0 m)
  | exact ha.mul_of_nonneg (fun n => pow_nonneg ha0 n)
      hb (fun m => pow_nonneg hb0 m)

/-- Convert a double Cauchy bound into absolute convergence inside the smaller bidisc. -/
private lemma bidisc_coeff_summable_of_bound
    (c : ℕ → ℕ → ℂ) (s t : ℂ) (r M : ℝ)
    (hr : 0 < r) (hs : ‖s‖ < r) (ht : ‖t‖ < r)
    (hbound : ∀ n m : ℕ, ‖c n m‖ ≤ M / r ^ n / r ^ m) :
    Summable (fun nm : ℕ × ℕ =>
      ‖c nm.1 nm.2 * s ^ nm.1 * t ^ nm.2‖) := by
  have hgeom : Summable (fun nm : ℕ × ℕ =>
      M * ((‖s‖ / r) ^ nm.1 * (‖t‖ / r) ^ nm.2)) :=
    (geometric_product_summable (‖s‖ / r) (‖t‖ / r)
      (div_nonneg (norm_nonneg s) hr.le)
      ((div_lt_one hr).2 hs)
      (div_nonneg (norm_nonneg t) hr.le)
      ((div_lt_one hr).2 ht)).mul_left M
  refine Summable.of_nonneg_of_le (fun nm => norm_nonneg _) ?_ hgeom
  intro nm
  calc
    ‖c nm.1 nm.2 * s ^ nm.1 * t ^ nm.2‖ =
        ‖c nm.1 nm.2‖ * ‖s‖ ^ nm.1 * ‖t‖ ^ nm.2 := by
      simp only [norm_mul, norm_pow]
    _ ≤ (M / r ^ nm.1 / r ^ nm.2) * ‖s‖ ^ nm.1 * ‖t‖ ^ nm.2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbound nm.1 nm.2)
          (pow_nonneg (norm_nonneg s) nm.1))
        (pow_nonneg (norm_nonneg t) nm.2)
    _ = M * ((‖s‖ / r) ^ nm.1 * (‖t‖ / r) ^ nm.2) := by
      simp only [div_pow]
      ring

/-- A function that is continuous on the bidisc and holomorphic in each variable is the sum of a double power series that
converges absolutely on the whole bidisc. -/
theorem bidisc_power_series_proved : BidiscPowerSeries := by
  intro L hL h1 h2
  let A : ℕ → ℂ → ℂ := fun n t => coeff (fun s => L (s, t)) n
  let c : ℕ → ℕ → ℂ := fun n m => coeff (A n) m
  have hA : ∀ n : ℕ, DifferentiableOn ℂ (A n) (ball (0 : ℂ) 1) := by
    intro n
    exact bidisc_left_coeff_differentiableOn L hL h1 h2 n
  refine ⟨c, ?_⟩
  intro s t hs ht
  have hsn : ‖s‖ < (1 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using hs
  have htn : ‖t‖ < (1 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using ht
  have hmax : max ‖s‖ ‖t‖ < (1 : ℝ) := by
    rcases le_total ‖s‖ ‖t‖ with hst | hts
    · simpa only [max_eq_right hst] using htn
    · simpa only [max_eq_left hts] using hsn
  obtain ⟨r, hmaxr, hr1⟩ := exists_between hmax
  have hsr : ‖s‖ < r :=
    lt_of_le_of_lt (le_max_left ‖s‖ ‖t‖) hmaxr
  have htr : ‖t‖ < r :=
    lt_of_le_of_lt (le_max_right ‖s‖ ‖t‖) hmaxr
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg s) hsr
  obtain ⟨M, _hM, hbound⟩ :=
    bidisc_coeff_uniform_bound L hL h1 hA r hr hr1
  have habs : Summable (fun nm : ℕ × ℕ =>
      ‖c nm.1 nm.2 * s ^ nm.1 * t ^ nm.2‖) :=
    bidisc_coeff_summable_of_bound c s t r M hr hsr htr hbound
  refine ⟨habs, ?_⟩
  apply bidisc_series_value L A c s t habs
  · exact coeff_hasSum_unit (fun z => L (z, t)) (h1 t ht) s hs
  · intro n
    exact coeff_hasSum_unit (A n) (hA n) t ht

end Robinson.Proofs
