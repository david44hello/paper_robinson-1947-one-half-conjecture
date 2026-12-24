/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Basic
public import Robinson.Proofs.Sec2Basic
public import Robinson.Proofs.Sec3Local

/-!
# From the circles to the disc

If `Re Q_f(z, w) > 0` for all distinct points `z, w` of every circle `|z| = r ≤ 1/2`, then `Γ f` is injective
on the closed disc `|z| ≤ 1/2`. The proof uses the minimum principle, the open mapping theorem and
compactness. It replaces the argument principle and the Jordan curve theorem of the paper.
-/

@[expose] public section

namespace Robinson.Proofs

open Robinson Complex Metric Filter Topology

/-- `Γ f` is holomorphic in the unit disc. -/
private lemma gam_differentiableOn {f : ℂ → ℂ} (hf : InS f) : DifferentiableOn ℂ (Gam f) (ball (0 : ℂ) 1) :=
  (hf.differentiableOn.add (differentiableOn_id.mul (hf.differentiableOn.deriv isOpen_ball))).div_const 2

/-- `(Γ f)'(0) = 1`. -/
private lemma deriv_gam_zero {f : ℂ → ℂ} (hf : InS f) : deriv (Gam f) 0 = 1 := by
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (by simp)
  have h1 : HasDerivAt f (deriv f 0) 0 := (hf.differentiableOn.differentiableAt h0).hasDerivAt
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    ((hf.differentiableOn.deriv isOpen_ball).differentiableAt h0).hasDerivAt
  have h3 : HasDerivAt (Gam f) ((deriv f 0 + (1 * deriv f 0 + 0 * deriv (deriv f) 0)) / 2) 0 :=
    (h1.add ((hasDerivAt_id' (0 : ℂ)).mul h2)).div_const 2
  rw [h3.deriv, hf.deriv_zero]
  norm_num

/-- The points `z e^{iε}`, `ε → 0+`, tend to `z` and are different from `z`. -/
private lemma tendsto_rotate_nhdsNE {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ε : ℝ => z * exp ((ε : ℂ) * I)) (𝓝[>] 0) (𝓝[≠] z) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous fun ε : ℝ => z * exp ((ε : ℂ) * I) := by fun_prop
    have h := hc.tendsto 0
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε h
    have h1 : exp ((ε : ℂ) * I) = 1 := mul_left_cancel₀ hz (by rw [mul_one]; exact h)
    have h2 : Real.sin ε = 0 := by rw [← exp_ofReal_mul_I_im, h1, one_im]
    have h3 : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [hε.2, Real.pi_gt_three])
    exact h3.ne' h2

/-- `Q_f(z, w)` is twice the quotient of the slopes of `Γ f` and of `f` between `z` and `w`. -/
private lemma Q_eq_slope {f : ℂ → ℂ} (hf : InS f) {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1)
    (hzw : z ≠ w) : Q f z w = 2 * (slope (Gam f) z w / slope f z w) := by
  have h1 := (lem_2_1_proved f hf z w hz hw hzw).1
  have h2 : f w - f z ≠ 0 := sub_ne_zero.mpr (sec2_f_ne_proved f hf z w hz hw hzw).symm
  have h3 : w - z ≠ 0 := sub_ne_zero.mpr hzw.symm
  have h4 : Gam f w - Gam f z = (1 / 2 : ℂ) * (f w - f z) * Q f z w := by linear_combination -h1
  simp only [slope_def_field]
  rw [h4]
  field_simp

/-- The limit of `Q_f(z, w)` for `w → z` on the circle: `Re (2 (Γ f)'(z) / f'(z)) ≥ 0`. -/
private lemma re_deriv_quotient_nonneg {f : ℂ → ℂ} (hf : InS f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0)
    (hQ : ∀ w : ℂ, ‖w‖ = ‖z‖ → z ≠ w → 0 < (Q f z w).re) :
    0 ≤ (2 * (deriv (Gam f) z / deriv f z)).re := by
  have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hG := ((gam_differentiableOn hf).differentiableAt hnhds).hasDerivAt.tendsto_slope
  have hF := (hf.differentiableOn.differentiableAt hnhds).hasDerivAt.tendsto_slope
  have hlim := ((hG.div hF (sec3_deriv_ne_zero_proved f hf z hz)).const_mul 2).comp (tendsto_rotate_nhdsNE hz0)
  have hre := (continuous_re.tendsto _).comp hlim
  refine ge_of_tendsto hre ?_
  filter_upwards [(tendsto_rotate_nhdsNE hz0).eventually self_mem_nhdsWithin] with ε hε
  have hne : z ≠ z * exp ((ε : ℂ) * I) := fun h => hε h.symm
  have hnorm : ‖z * exp ((ε : ℂ) * I)‖ = ‖z‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hw : z * exp ((ε : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm]
    exact mem_ball_zero_iff.mp hz
  have h := hQ _ hnorm hne
  rw [Q_eq_slope hf hz hw hne] at h
  exact h.le

/-- The derivative of `Γ f` has no zero in the open disc `|z| < ½`: `Re ((Γ f)'/f') ≥ 0` on every circle, and the
minimum principle. -/
theorem deriv_gam_ne_zero_of_circles (f : ℂ → ℂ) (hf : InS f)
    (hQ : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ z w : ℂ, ‖z‖ = r → ‖w‖ = r → z ≠ w → 0 < (Q f z w).re) :
    ∀ a ∈ ball (0 : ℂ) (1 / 2), deriv (Gam f) a ≠ 0 := by
  intro a ha hda
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by simp
  set H : ℂ → ℂ := fun z => 2 * (deriv (Gam f) z / deriv f z) with hH
  have hHan : AnalyticOnNhd ℂ H (ball (0 : ℂ) (1 / 2)) := by
    have hG := ((gam_differentiableOn hf).analyticOnNhd isOpen_ball).deriv
    have hF := (hf.differentiableOn.analyticOnNhd isOpen_ball).deriv
    exact fun z hz => analyticAt_const.mul
      ((hG z (hsub hz)).div (hF z (hsub hz)) (sec3_deriv_ne_zero_proved f hf z (hsub hz)))
  have hH0 : H 0 = 2 := by simp [hH, deriv_gam_zero hf, hf.deriv_zero]
  have hHa : H a = 0 := by simp [hH, hda]
  have hnonneg : ∀ z ∈ ball (0 : ℂ) (1 / 2), 0 ≤ (H z).re := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hH0]
      norm_num
    · exact re_deriv_quotient_nonneg hf (hsub hz) hz0 fun w hw hzw =>
        hQ ‖z‖ (norm_pos_iff.mpr hz0) (mem_ball_zero_iff.mp hz).le z w rfl hw hzw
  rcases hHan.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | hopen
  · have h2 : (2 : ℂ) = 0 := hH0.symm.trans ((hc 0 h0).trans ((hc a ha).symm.trans hHa))
    exact two_ne_zero h2
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen _ subset_rfl isOpen_ball) 0 ⟨a, ha, hHa⟩
    have hmem : ((-(ε / 2) : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      linarith
    obtain ⟨b, hb, hHb⟩ := hball hmem
    have h := hnonneg b hb
    rw [hHb, ofReal_re] at h
    linarith

/-- A holomorphic function has a nonzero strict derivative at every point where its derivative is not zero. -/
private lemma hasStrictDerivAt_of_ball {G : ℂ → ℂ} {R ρ : ℝ} (hRρ : R < ρ)
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) ρ)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) R) :
    HasStrictDerivAt G (deriv G a) a :=
  (hG.analyticAt (isOpen_ball.mem_nhds (ball_subset_ball hRρ.le ha))).hasStrictDerivAt

/-- Near a point with `G' ≠ 0`, two points with the same value of `G` are equal. -/
private lemma eventually_injective_pair {G : ℂ → ℂ} {R ρ : ℝ} (hRρ : R < ρ)
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) ρ)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) R) (hda : deriv G a ≠ 0) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (a, a), G p.1 = G p.2 → p.1 = p.2 := by
  have h := (hasStrictDerivAt_of_ball hRρ hG ha).eventually_left_inverse hda
  rw [nhds_prod_eq]
  filter_upwards [h.prod_mk h] with p hp hGp
  rw [← hp.1, ← hp.2, hGp]

/-- If `G` is continuous on `|z| ≤ R`, locally injective in `|z| < R` and not injective on `|z| ≤ R`, then among the
pairs `z ≠ w` with `G z = G w` there is one with the smallest `max |z| |w|`. -/
private lemma exists_minimal_pair {G : ℂ → ℂ} {R : ℝ} (hcont : ContinuousOn G (closedBall (0 : ℂ) R))
    (hloc : ∀ a : ℂ, ‖a‖ < R → ∀ᶠ p : ℂ × ℂ in 𝓝 (a, a), G p.1 = G p.2 → p.1 = p.2)
    (hinj : ¬ Set.InjOn G (closedBall (0 : ℂ) R)) :
    ∃ a b : ℂ, ‖a‖ ≤ R ∧ ‖b‖ ≤ R ∧ a ≠ b ∧ G a = G b ∧
      ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y → G x = G y → max ‖a‖ ‖b‖ ≤ max ‖x‖ ‖y‖ := by
  set B : Set (ℂ × ℂ) := closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) R with hB
  set U : Set (ℂ × ℂ) := {p | ∀ᶠ q in 𝓝 p, G q.1 = G q.2 → q.1 = q.2} with hU
  have hBc : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hUo : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hdiff : ContinuousOn (fun p : ℂ × ℂ => G p.1 - G p.2) B :=
    (hcont.comp continuousOn_fst fun p hp => hp.1).sub (hcont.comp continuousOn_snd fun p hp => hp.2)
  have hZ : IsClosed (B ∩ (fun p : ℂ × ℂ => G p.1 - G p.2) ⁻¹' {0}) :=
    hdiff.preimage_isClosed_of_isClosed hBc.isClosed isClosed_singleton
  have hLc : IsCompact ((B ∩ (fun p : ℂ × ℂ => G p.1 - G p.2) ⁻¹' {0}) \ U) :=
    (hBc.of_isClosed_subset hZ Set.inter_subset_left).diff hUo
  have hmem : ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y → G x = G y →
      (x, y) ∈ (B ∩ (fun p : ℂ × ℂ => G p.1 - G p.2) ⁻¹' {0}) \ U := by
    intro x y hx hy hxy hGxy
    refine ⟨⟨⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_zero_iff.mpr hy⟩, sub_eq_zero.mpr hGxy⟩, fun h => ?_⟩
    exact hxy ((show ∀ᶠ q in 𝓝 (x, y), G q.1 = G q.2 → q.1 = q.2 from h).self_of_nhds hGxy)
  simp only [Set.InjOn, not_forall] at hinj
  obtain ⟨z, hz, w, hw, hGzw, hzw⟩ := hinj
  rw [mem_closedBall_zero_iff] at hz hw
  have hm : Continuous fun p : ℂ × ℂ => max ‖p.1‖ ‖p.2‖ := by fun_prop
  obtain ⟨⟨a, b⟩, ⟨⟨⟨ha, hb⟩, hGab⟩, hnU⟩, hmin⟩ := hLc.exists_isMinOn ⟨_, hmem z w hz hw hzw hGzw⟩ hm.continuousOn
  have hmin' : ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y → G x = G y → max ‖a‖ ‖b‖ ≤ max ‖x‖ ‖y‖ :=
    fun x y hx hy hxy hGxy => hmin (hmem x y hx hy hxy hGxy)
  have ha' : ‖a‖ ≤ R := mem_closedBall_zero_iff.mp ha
  have hb' : ‖b‖ ≤ R := mem_closedBall_zero_iff.mp hb
  by_cases hab : a = b
  · subst hab
    have hR : R ≤ ‖a‖ := not_lt.mp fun h => hnU (hloc a h)
    refine ⟨z, w, hz, hw, hzw, hGzw, fun x y hx hy hxy hGxy => ?_⟩
    have h := hmin' x y hx hy hxy hGxy
    rw [max_self] at h
    exact (max_le hz hw).trans (hR.trans h)
  · exact ⟨a, b, ha', hb', hab, sub_eq_zero.mp hGab, hmin'⟩

/-- If `G a = G b` with `|b| < |a| ≤ R`, then `G` is open at `b`, so some pair of distinct points inside `|z| < |a|`
has the same value of `G`. -/
private lemma exists_smaller_pair {G : ℂ → ℂ} {R ρ : ℝ} (hRρ : R < ρ)
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) ρ)) (hd : ∀ a ∈ ball (0 : ℂ) R, deriv G a ≠ 0) {a b : ℂ}
    (ha : ‖a‖ ≤ R) (hba : ‖b‖ < ‖a‖) (hGab : G a = G b) :
    ∃ x y : ℂ, ‖x‖ < ‖a‖ ∧ ‖y‖ < ‖a‖ ∧ x ≠ y ∧ G x = G y := by
  have hbR : b ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hba.trans_le ha)
  have hne : a ≠ b := fun h => hba.ne' (congrArg norm h)
  have ha0 : ‖a‖ ≠ 0 := ((norm_nonneg b).trans_lt hba).ne'
  obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := t2_separation hne
  have hVb : V ∩ ball (0 : ℂ) ‖a‖ ∈ 𝓝 b :=
    inter_mem (hVo.mem_nhds hbV) (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hba))
  have himg : G '' (V ∩ ball (0 : ℂ) ‖a‖) ∈ 𝓝 (G a) := by
    rw [hGab, ← (hasStrictDerivAt_of_ball hRρ hG hbR).map_nhds_eq (hd b hbR)]
    exact image_mem_map hVb
  have hca : ContinuousAt G a :=
    (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (ha.trans_lt hRρ)))).continuousAt
  have hcl : a ∈ closure (ball (0 : ℂ) ‖a‖) := by
    rw [closure_ball _ ha0]
    exact mem_closedBall_zero_iff.mpr le_rfl
  obtain ⟨x, hx, hxU, y, ⟨hyV, hy⟩, hGyx⟩ :=
    ((mem_closure_iff_frequently.mp hcl).and_eventually ((hUo.eventually_mem haU).and
      (hca.eventually_mem himg))).exists
  exact ⟨x, y, mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy, hUV.ne_of_mem hxU hyV, hGyx.symm⟩

/-- A holomorphic function that is injective on every circle `|z| = r ≤ R` and has no critical point in `|z| < R` is
injective on the closed disc `|z| ≤ R`. -/
theorem injOn_closedBall_of_spheres {G : ℂ → ℂ} {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) ρ)) (hd : ∀ a ∈ ball (0 : ℂ) R, deriv G a ≠ 0)
    (hs : ∀ r : ℝ, 0 < r → r ≤ R → Set.InjOn G (sphere (0 : ℂ) r)) :
    Set.InjOn G (closedBall (0 : ℂ) R) := by
  by_contra hinj
  have hcont : ContinuousOn G (closedBall (0 : ℂ) R) :=
    hG.continuousOn.mono (closedBall_subset_ball hRρ)
  obtain ⟨a, b, ha, hb, hab, hGab, hmin⟩ := exists_minimal_pair hcont
    (fun a ha => eventually_injective_pair hRρ hG (mem_ball_zero_iff.mpr ha) (hd a (mem_ball_zero_iff.mpr ha))) hinj
  rcases lt_trichotomy ‖a‖ ‖b‖ with h | h | h
  · obtain ⟨x, y, hx, hy, hxy, hGxy⟩ := exists_smaller_pair hRρ hG hd hb h hGab.symm
    have h1 := hmin x y (hx.le.trans hb) (hy.le.trans hb) hxy hGxy
    rw [max_eq_right h.le] at h1
    exact absurd (max_lt hx hy) (not_lt.mpr h1)
  · have hpos : 0 < ‖a‖ := by
      refine norm_pos_iff.mpr fun h0 => hab ?_
      rw [h0, norm_zero] at h
      rw [h0, norm_eq_zero.mp h.symm]
    exact hab (hs ‖a‖ hpos ha (mem_sphere_zero_iff_norm.mpr rfl) (mem_sphere_zero_iff_norm.mpr h.symm) hGab)
  · obtain ⟨x, y, hx, hy, hxy, hGxy⟩ := exists_smaller_pair hRρ hG hd ha h hGab
    have h1 := hmin x y (hx.le.trans ha) (hy.le.trans ha) hxy hGxy
    rw [max_eq_left h.le] at h1
    exact absurd (max_lt hx hy) (not_lt.mpr h1)

/-- The step from Theorem 1.2 to Theorem 1.1. -/
theorem gam_injOn_of_circles (f : ℂ → ℂ) (hf : InS f)
    (hQ : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ z w : ℂ, ‖z‖ = r → ‖w‖ = r → z ≠ w → 0 < (Q f z w).re) :
    Set.InjOn (Gam f) (closedBall (0 : ℂ) (1 / 2)) := by
  refine injOn_closedBall_of_spheres (ρ := 1) (by norm_num) (by norm_num) (gam_differentiableOn hf)
    (deriv_gam_ne_zero_of_circles f hf hQ) ?_
  intro r hr hr2 z hz w hw hGzw
  by_contra hzw
  rw [mem_sphere_zero_iff_norm] at hz hw
  have hz1 : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    linarith
  have hw1 : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    linarith
  have h := hQ r hr hr2 z w hz hw hzw
  rw [(lem_2_1_proved f hf z w hz1 hw1 hzw).2.mp hGzw, zero_re] at h
  exact lt_irrefl 0 h

end Robinson.Proofs
