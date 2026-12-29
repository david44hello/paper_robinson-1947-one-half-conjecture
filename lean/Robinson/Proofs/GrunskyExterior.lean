/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Grunsky
public import Robinson.PlaneDegree.AreaAndGrunsky
public import Robinson.OtherFacts
public import Robinson.Proofs.Sec3Local

/-!
# From the exterior of the disc to the disc

The strong Grunsky inequality is a theorem about functions that are univalent in `|ζ| > 1`. It is proved in
`PlaneDegree/AreaAndGrunsky.lean`. The change of
variables `G(ζ) = 1/g(1/ζ)` gives it for the class `𝒮`.
-/

@[expose] public section

namespace Robinson

open Complex Metric Filter Topology

namespace Proofs

private lemma exterior_ne_zero {ζ : ℂ} (hζ : 1 < ‖ζ‖) : ζ ≠ 0 := by
  exact norm_pos_iff.mp (lt_trans zero_lt_one hζ)

private lemma exterior_inv_mem_ball {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    ζ⁻¹ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_inv]
  exact inv_lt_one_of_one_lt₀ hζ

private lemma exterior_map_ne_zero (g : ℂ → ℂ) (hg : InS g)
    {ζ : ℂ} (hζ : 1 < ‖ζ‖) : g ζ⁻¹ ≠ 0 := by
  intro heq
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hinv : ζ⁻¹ = 0 :=
    hg.injOn (exterior_inv_mem_ball hζ) hzero (heq.trans hg.map_zero.symm)
  exact (inv_ne_zero (exterior_ne_zero hζ)) hinv

/-- Dividing by the coordinate shifts the second Taylor coefficient to the first derivative. -/
private lemma exterior_dslope_hasDerivAt (g : ℂ → ℂ) (hg : InS g) :
    HasDerivAt (dslope g 0) (coeff g 2) 0 := by
  let q : ℂ → ℂ := dslope g 0
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (by simp)
  have hq : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
    (differentiableOn_dslope hball).2 hg.differentiableOn
  have hq0 : DifferentiableAt ℂ q (0 : ℂ) :=
    hq.differentiableAt hball
  have hqa : AnalyticAt ℂ q (0 : ℂ) := by
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ?_ hq0.continuousAt
    have hb : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds hball
    filter_upwards [hb] with z hz
    exact hq.differentiableAt (isOpen_ball.mem_nhds hz)
  have hprod : g = fun z : ℂ => z * q z := by
    funext z
    have hz := sub_smul_dslope g (0 : ℂ) z
    simpa only [sub_zero, hg.map_zero, smul_eq_mul] using hz.symm
  have hdprod : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 →
      deriv g z = q z + z * deriv q z := by
    intro z hz
    have hdq : HasDerivAt q (deriv q z) z :=
      (hq.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hmul : HasDerivAt (fun w : ℂ => w * q w)
        (q z + z * deriv q z) z := by
      convert (hasDerivAt_id z).mul hdq using 1 <;>
        first
        | rfl
        | (funext w; rfl)
        | (simp only [id_eq]; ring)
    exact (congrArg (fun f : ℂ → ℂ => deriv f z) hprod).trans hmul.deriv
  have hd2 : HasDerivAt (fun z : ℂ => q z + z * deriv q z)
      (deriv q 0 + deriv q 0) (0 : ℂ) := by
    convert
      (hq0.hasDerivAt.add
        ((hasDerivAt_id (0 : ℂ)).mul hqa.deriv.differentiableAt.hasDerivAt))
      using 1 <;>
      first
      | rfl
      | (funext z; rfl)
      | (simp only [id_eq]; ring)
  have hdg2 : HasDerivAt (deriv g) (deriv q 0 + deriv q 0) (0 : ℂ) := by
    apply hd2.congr_of_eventuallyEq
    filter_upwards [hball] with z hz
    exact hdprod z hz
  have hiter : iteratedDeriv 2 g 0 = deriv (deriv g) 0 := by
    rw [iteratedDeriv_eq_iterate]
    rfl
  have hc : coeff g 2 = deriv q 0 := by
    unfold coeff
    rw [hiter, hdg2.deriv]
    norm_num [Nat.factorial] <;> ring
  change HasDerivAt q (coeff g 2) (0 : ℂ)
  rw [hc]
  exact hq0.hasDerivAt

/-- `1/g(1/ζ) - ζ` has the limit `-g''(0)/2` as `ζ → ∞`. -/
theorem exterior_tendsto (g : ℂ → ℂ) (hg : InS g) :
    Tendsto (fun ζ : ℂ => (g ζ⁻¹)⁻¹ - ζ) (Bornology.cobounded ℂ) (𝓝 (-coeff g 2)) := by
  have hdk : HasDerivAt (dslope g 0) (coeff g 2) 0 :=
    exterior_dslope_hasDerivAt g hg
  have hk0 : dslope g 0 0 = 1 := by
    rw [dslope_same, hg.deriv_zero]
  have hkcont : Tendsto (dslope g 0) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    simpa only [hk0] using
      (hdk.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))
  have hlim :
      Tendsto (fun u : ℂ => -(slope (dslope g 0) 0 u) / dslope g 0 u)
        (𝓝[≠] (0 : ℂ)) (𝓝 (-coeff g 2)) := by
    convert
      (hdk.tendsto_slope.neg.div hkcont (one_ne_zero : (1 : ℂ) ≠ 0)) using 1 <;>
      simp only [div_one] <;>
      (funext u; simp only [Pi.div_apply, Pi.neg_apply])
  have hball : ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds (by simp))
  have hpunctured :
      Tendsto (fun u : ℂ => (g u)⁻¹ - u⁻¹)
        (𝓝[≠] (0 : ℂ)) (𝓝 (-coeff g 2)) := by
    apply Tendsto.congr' ?_ hlim
    filter_upwards [self_mem_nhdsWithin, hball] with u hu hub
    have hu0 : u ≠ 0 := by
      simpa using hu
    have hgu : g u ≠ 0 := by
      intro heq
      exact hu0 (hg.injOn hub (by simp) (heq.trans hg.map_zero.symm))
    have hqu : dslope g 0 u = g u / u := by
      rw [dslope_of_ne g hu0]
      simp [slope_def_field, hg.map_zero]
    simp only [slope_def_field, hk0, sub_zero, hqu]
    field_simp [hu0, hgu] <;> ring
  simpa only [Function.comp_def, inv_inv] using
    hpunctured.comp (Filter.tendsto_inv₀_cobounded' (α := ℂ))

/-- For `s = 1/ζ` and `t = 1/ω` the difference quotient of `1/g(1/ζ)` is the quotient under the logarithm of the
Grunsky kernel of `g`. -/
theorem exterior_quotient (g : ℂ → ℂ) (hg : InS g) (ζ ω : ℂ) (hζ : 1 < ‖ζ‖) (hω : 1 < ‖ω‖) (hne : ζ ≠ ω) :
    ((g ζ⁻¹)⁻¹ - (g ω⁻¹)⁻¹) / (ζ - ω) = kernelQuot g ζ⁻¹ ω⁻¹ := by
  have hζ0 : ζ ≠ 0 := exterior_ne_zero hζ
  have hω0 : ω ≠ 0 := exterior_ne_zero hω
  have hgζ : g ζ⁻¹ ≠ 0 := exterior_map_ne_zero g hg hζ
  have hgω : g ω⁻¹ ≠ 0 := exterior_map_ne_zero g hg hω
  have hinv : ζ⁻¹ ≠ ω⁻¹ := fun heq => hne (inv_injective heq)
  simp only [kernelQuot, if_neg hinv, if_neg (inv_ne_zero hζ0),
    if_neg (inv_ne_zero hω0)]
  field_simp [hζ0, hω0, hgζ, hgω, sub_ne_zero.mpr hne,
    sub_ne_zero.mpr hne.symm, sub_ne_zero.mpr hinv] <;> ring

/-- The strong Grunsky inequality for the class `𝒮`, from the inequality for functions that are
univalent in `|ζ| > 1`. -/
theorem grunskyInequalityS_of_exterior (h : StrongGrunskyInequality) : GrunskyInequalityS := by
  intro g γ hg hγ
  refine h (fun ζ : ℂ => (g ζ⁻¹)⁻¹) (-coeff g 2) γ ?_ ?_
    (exterior_tendsto g hg) hγ.1 ?_
  · intro ζ hζ
    have hinv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) ζ :=
      differentiableAt_id.inv (exterior_ne_zero hζ)
    have hdg : DifferentiableAt ℂ g ζ⁻¹ :=
      hg.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (exterior_inv_mem_ball hζ))
    exact ((hdg.comp ζ hinv).inv
      (exterior_map_ne_zero g hg hζ)).differentiableWithinAt
  · intro ζ hζ ω hω heq
    apply inv_injective
    apply hg.injOn (exterior_inv_mem_ball hζ) (exterior_inv_mem_ball hω)
    exact inv_injective heq
  · intro ζ ω hζ hω hne
    obtain ⟨hsum, hexp⟩ :=
      hγ.2 (ζ⁻¹) (ω⁻¹) (exterior_inv_mem_ball hζ) (exterior_inv_mem_ball hω)
    exact ⟨hsum, hexp.trans (exterior_quotient g hg ζ ω hζ hω hne).symm⟩

/-- The strong Grunsky inequality for the class `𝒮`. -/
theorem grunsky_inequality_proved : GrunskyInequalityS :=
  grunskyInequalityS_of_exterior PlaneDegree.strong_grunsky_inequality

end Proofs

end Robinson
