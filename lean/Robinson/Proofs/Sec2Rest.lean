/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Basic
public import Robinson.OtherFacts
public import Robinson.Proofs.Sec2Basic
public import Robinson.Proofs.Normalize
public import Robinson.Proofs.Koebe
public import Robinson.Proofs.Connector

/-!
# The normal position of a pair of points

The normal form of two points of a circle (Section 2), and the quotient of the Koebe function near `-1/2`.
-/

@[expose] public section

namespace Robinson.Proofs

open Robinson Complex Metric Filter Topology
open ComplexConjugate
open scoped Matrix

/-! ### The points `z_θ = ½ e^{iθ/2}` and `conj z_θ` -/

/-- `|z_θ| = ½`. -/
private lemma norm_zθ (θ : ℝ) : ‖zθ θ‖ = 1 / 2 := by
  unfold zθ
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one, Complex.norm_ofNat]

private lemma zθ_mem_ball (θ : ℝ) : zθ θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_zθ]; norm_num

private lemma conj_zθ_mem_ball (θ : ℝ) : conj (zθ θ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_conj, norm_zθ]; norm_num

/-- `conj z_θ = ½ e^{-iθ/2}`. -/
private lemma conj_zθ (θ : ℝ) : conj (zθ θ) = (1 / 2 : ℂ) * exp (((-(θ / 2) : ℝ) : ℂ) * I) := by
  unfold zθ
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one,
    Complex.conj_ofNat]
  congr 2
  push_cast
  ring

/-- `Im z_θ = sin(θ/2)/2`. -/
private lemma im_zθ (θ : ℝ) : (zθ θ).im = Real.sin (θ / 2) / 2 := by
  unfold zθ
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp
  ring

/-- For `0 < θ ≤ π`, `z_θ ≠ conj z_θ`, since `Im z_θ = sin(θ/2)/2 > 0`. -/
private lemma zθ_ne_conj {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ Real.pi) : zθ θ ≠ conj (zθ θ) := by
  intro h
  have him : (zθ θ).im = 0 := conj_eq_iff_im.mp h.symm
  rw [im_zθ] at him
  have hs : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  linarith

/-- `e^{iφ} · ½ e^{iψ} = ½ e^{i(φ + ψ)}`. -/
private lemma rot_half_exp (φ ψ : ℝ) :
    exp ((φ : ℂ) * I) * ((1 / 2 : ℂ) * exp ((ψ : ℂ) * I)) =
      (1 / 2 : ℂ) * exp (((φ + ψ : ℝ) : ℂ) * I) := by
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- By Lemma 2.3 (rotation): `Q_{f_φ}(z_θ, conj z_θ) = Q_f(½ e^{i(φ+θ/2)}, ½ e^{i(φ-θ/2)})`. -/
private lemma Q_rotate_zθ {f : ℂ → ℂ} (hf : InS f) (φ θ : ℝ) :
    Q (rotate φ f) (zθ θ) (conj (zθ θ)) =
      Q f ((1 / 2 : ℂ) * exp (((φ + θ / 2 : ℝ) : ℂ) * I))
        ((1 / 2 : ℂ) * exp (((φ - θ / 2 : ℝ) : ℂ) * I)) := by
  rw [(lem_2_3_rot_proved f hf φ).2 _ _ (zθ_mem_ball θ) (conj_zθ_mem_ball θ), conj_zθ]
  unfold zθ
  rw [rot_half_exp, rot_half_exp, ← sub_eq_add_neg]

/-! ### The normal form of a pair of points on the circle `|z| = ½` -/

/-- A point of modulus `½` is `½ e^{iα}` for some real `α`. -/
private lemma exists_half_exp {z : ℂ} (hz : ‖z‖ = 1 / 2) :
    ∃ α : ℝ, z = (1 / 2 : ℂ) * exp ((α : ℂ) * I) := by
  refine ⟨arg z, ?_⟩
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [hz]
  push_cast
  ring

/-- Two distinct points `z, w` of modulus `½`: `w = z e^{iψ}` with `-π < ψ ≤ π` and `ψ ≠ 0`. -/
private lemma exists_ratio_angle {z w : ℂ} (hz : ‖z‖ = 1 / 2) (hw : ‖w‖ = 1 / 2) (hzw : z ≠ w) :
    ∃ ψ : ℝ, -Real.pi < ψ ∧ ψ ≤ Real.pi ∧ ψ ≠ 0 ∧ w = z * exp ((ψ : ℂ) * I) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hun : ‖w / z‖ = 1 := by
    rw [norm_div, hz, hw]; norm_num
  have hu_eq : w / z = exp ((arg (w / z) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (w / z)]
    rw [hun, ofReal_one, one_mul]
  have hw_eq : w = z * exp ((arg (w / z) : ℂ) * I) := by
    rw [← hu_eq]; field_simp
  refine ⟨arg (w / z), neg_pi_lt_arg _, arg_le_pi _, ?_, hw_eq⟩
  intro h0
  apply hzw
  rw [hw_eq, h0]
  simp

/-- The angles of the normal form: `θ = |ψ| ∈ (0, π]` and `φ = α + ψ/2`. -/
private lemma exists_normal_form (z w : ℂ) (hz : ‖z‖ = 1 / 2) (hw : ‖w‖ = 1 / 2) (hzw : z ≠ w) :
    ∃ φ θ : ℝ, 0 < θ ∧ θ ≤ Real.pi ∧
      ((z = (1 / 2 : ℂ) * exp (((φ + θ / 2 : ℝ) : ℂ) * I) ∧
          w = (1 / 2 : ℂ) * exp (((φ - θ / 2 : ℝ) : ℂ) * I)) ∨
        (w = (1 / 2 : ℂ) * exp (((φ + θ / 2 : ℝ) : ℂ) * I) ∧
          z = (1 / 2 : ℂ) * exp (((φ - θ / 2 : ℝ) : ℂ) * I))) := by
  obtain ⟨ψ, hψlo, hψhi, hψ0, rfl⟩ := exists_ratio_angle hz hw hzw
  obtain ⟨α, rfl⟩ := exists_half_exp hz
  have hw' : (1 / 2 : ℂ) * exp ((α : ℂ) * I) * exp ((ψ : ℂ) * I) =
      (1 / 2 : ℂ) * exp (((α + ψ : ℝ) : ℂ) * I) := by
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hw']
  rcases lt_or_gt_of_ne hψ0 with hneg | hpos
  · refine ⟨α + ψ / 2, -ψ, by linarith, by linarith, Or.inl ⟨?_, ?_⟩⟩
    · rw [show α + ψ / 2 + -ψ / 2 = α by ring]
    · rw [show α + ψ / 2 - -ψ / 2 = α + ψ by ring]
  · refine ⟨α + ψ / 2, ψ, hpos, hψhi, Or.inr ⟨?_, ?_⟩⟩
    · rw [show α + ψ / 2 + ψ / 2 = α + ψ by ring]
    · rw [show α + ψ / 2 - ψ / 2 = α by ring]

theorem sec2_pair_normal_form_proved (z w : ℂ) (hz : ‖z‖ = 1 / 2) (hw : ‖w‖ = 1 / 2) (hzw : z ≠ w) :
    ∃ φ θ : ℝ, 0 < θ ∧ θ ≤ Real.pi ∧
      ((z = (1 / 2 : ℂ) * exp (((φ + θ / 2 : ℝ) : ℂ) * I) ∧ w = (1 / 2 : ℂ) * exp (((φ - θ / 2 : ℝ) : ℂ) * I)) ∨
        (w = (1 / 2 : ℂ) * exp (((φ + θ / 2 : ℝ) : ℂ) * I) ∧ z = (1 / 2 : ℂ) * exp (((φ - θ / 2 : ℝ) : ℂ) * I))) ∧
      ∀ f : ℂ → ℂ, InS f → Q f z w = Q (rotate φ f) (zθ θ) (conj (zθ θ)) := by
  obtain ⟨φ, θ, hθ0, hθπ, hpos⟩ := exists_normal_form z w hz hw hzw
  refine ⟨φ, θ, hθ0, hθπ, hpos, fun f hf => ?_⟩
  rw [Q_rotate_zθ hf]
  rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact sec2_Q_symm_proved f _ _

theorem sec2_values_eq_proved :
    {v : ℂ | ∃ f : ℂ → ℂ, InS f ∧ ∃ z w : ℂ, ‖z‖ = 1 / 2 ∧ ‖w‖ = 1 / 2 ∧ z ≠ w ∧ v = Q f z w} =
      {v : ℂ | ∃ f : ℂ → ℂ, InS f ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ Real.pi ∧ v = Q f (zθ θ) (conj (zθ θ))} := by
  ext v
  constructor
  · rintro ⟨f, hf, z, w, hz, hw, hzw, rfl⟩
    obtain ⟨φ, θ, hθ0, hθπ, -, hQ⟩ := sec2_pair_normal_form_proved z w hz hw hzw
    exact ⟨rotate φ f, (lem_2_3_rot_proved f hf φ).1, θ, hθ0, hθπ, hQ f hf⟩
  · rintro ⟨f, hf, θ, hθ0, hθπ, rfl⟩
    exact ⟨f, hf, zθ θ, conj (zθ θ), norm_zθ θ, by rw [Complex.norm_conj, norm_zθ],
      zθ_ne_conj hθ0 hθπ, rfl⟩

/-! ### The Koebe function near the diagonal -/

/-- The closed form `Q_k(z, w) = 2 (1 - 3zw + zw(z + w)) / ((1 - z)(1 - w)(1 - zw))`. -/
private noncomputable def Rk (p : ℂ × ℂ) : ℂ :=
  2 * (1 - 3 * (p.1 * p.2) + p.1 * p.2 * (p.1 + p.2)) / ((1 - p.1) * (1 - p.2) * (1 - p.1 * p.2))

/-- `Q_k(z, w) = R_k(z, w)` for distinct `z, w ≠ 1` with `zw ≠ 1`: here
`k(z) - k(w) = (z - w)(1 - zw)/((1-z)²(1-w)²)` and
`zk'(z) - wk'(w) = (z - w)(z²w² + zw² + z²w - 6zw + z + w + 1)/((1-z)³(1-w)³)`. -/
private lemma Q_koebe_eq {z w : ℂ} (hz : z ≠ 1) (hw : w ≠ 1) (hzw1 : 1 - z * w ≠ 0) (hzw : z ≠ w) :
    Q koebe z w = Rk (z, w) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hden : koebe z - koebe w = (z - w) * (1 - z * w) / ((1 - z) ^ 2 * (1 - w) ^ 2) := by
    unfold koebe
    field_simp
    ring
  have hnum : z * deriv koebe z - w * deriv koebe w =
      (z - w) * (z ^ 2 * w ^ 2 + z * w ^ 2 + z ^ 2 * w - 6 * z * w + z + w + 1) /
        ((1 - z) ^ 3 * (1 - w) ^ 3) := by
    rw [deriv_koebe hz, deriv_koebe hw]
    field_simp
    ring
  unfold Q Rk
  rw [hden, hnum]
  field_simp
  ring

private lemma Rk_continuousAt : ContinuousAt Rk ((-1 / 2 : ℂ), (-1 / 2 : ℂ)) := by
  unfold Rk
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · norm_num

private lemma Rk_val : Rk ((-1 / 2 : ℂ), (-1 / 2 : ℂ)) = 0 := by
  norm_num [Rk]

/-- `Q_k(z, w) → 0` as `z, w → -½` along the circle with `z ≠ w`. -/
private lemma koebe_tendsto :
    Tendsto (fun p : ℂ × ℂ => Q koebe p.1 p.2)
        (𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 / 2 ∧ ‖p.2‖ = 1 / 2 ∧ p.1 ≠ p.2}] ((-1 / 2 : ℂ), (-1 / 2 : ℂ)))
        (𝓝 0) := by
  have hR : Tendsto Rk
      (𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 / 2 ∧ ‖p.2‖ = 1 / 2 ∧ p.1 ≠ p.2}] ((-1 / 2 : ℂ), (-1 / 2 : ℂ)))
      (𝓝 0) := by
    have h := Rk_continuousAt.tendsto
    rw [Rk_val] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' ?_ hR
  have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((-1 / 2 : ℂ), (-1 / 2 : ℂ)), p.1 ≠ 1 :=
    continuousAt_fst.eventually_ne (by norm_num)
  have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((-1 / 2 : ℂ), (-1 / 2 : ℂ)), p.2 ≠ 1 :=
    continuousAt_snd.eventually_ne (by norm_num)
  have h3 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((-1 / 2 : ℂ), (-1 / 2 : ℂ)), 1 - p.1 * p.2 ≠ 0 :=
    (by fun_prop : ContinuousAt (fun p : ℂ × ℂ => 1 - p.1 * p.2) ((-1 / 2 : ℂ), (-1 / 2 : ℂ))).eventually_ne
      (by norm_num)
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
    self_mem_nhdsWithin] with p hp1 hp2 hp3 hS
  exact (Q_koebe_eq hp1 hp2 hp3 hS.2.2).symm

/-- `k_π(z) = e^{-iπ} k(e^{iπ} z) = -k(-z)`. -/
private lemma rotate_pi_koebe (z : ℂ) : rotate Real.pi koebe z = -koebe (-z) := by
  unfold rotate
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- `Q_{k_π}(z_θ, conj z_θ) = Q_k(-z_θ, -conj z_θ)` (Lemma 2.3 with `e^{iπ} = -1`). -/
private lemma Q_koebe_rot (θ : ℝ) :
    Q (rotate Real.pi koebe) (zθ θ) (conj (zθ θ)) = Q koebe (-zθ θ) (-conj (zθ θ)) := by
  rw [(lem_2_3_rot_proved koebe koebe_mem_S_proved Real.pi).2 _ _ (zθ_mem_ball θ)
    (conj_zθ_mem_ball θ), Complex.exp_pi_mul_I, neg_one_mul, neg_one_mul]

private lemma zθ_zero : zθ 0 = 1 / 2 := by
  simp [zθ]

private lemma continuous_zθ : Continuous zθ := by
  unfold zθ
  fun_prop

/-- `(-z_θ, -conj z_θ) → (-½, -½)` as `θ → 0`. -/
private lemma pair_tendsto :
    Tendsto (fun θ : ℝ => (-zθ θ, -conj (zθ θ))) (𝓝[>] 0) (𝓝 ((-1 / 2 : ℂ), (-1 / 2 : ℂ))) := by
  have hc : Continuous (fun θ : ℝ => (-zθ θ, -conj (zθ θ))) :=
    continuous_zθ.neg.prodMk (Complex.continuous_conj.comp continuous_zθ).neg
  have h0 : (-zθ 0, -conj (zθ 0)) = ((-1 / 2 : ℂ), (-1 / 2 : ℂ)) := by
    rw [zθ_zero, map_div₀, map_one, Complex.conj_ofNat, neg_div]
  have h := hc.tendsto 0
  rw [h0] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- For `0 < θ ≤ π` the pair `(-z_θ, -conj z_θ)` consists of distinct points of the circle `|z| = ½`. -/
private lemma pair_mem_set {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    (-zθ θ, -conj (zθ θ)) ∈ {p : ℂ × ℂ | ‖p.1‖ = 1 / 2 ∧ ‖p.2‖ = 1 / 2 ∧ p.1 ≠ p.2} := by
  refine ⟨?_, ?_, ?_⟩
  · show ‖-zθ θ‖ = 1 / 2
    rw [norm_neg, norm_zθ]
  · show ‖-conj (zθ θ)‖ = 1 / 2
    rw [norm_neg, Complex.norm_conj, norm_zθ]
  · show -zθ θ ≠ -conj (zθ θ)
    exact fun h => zθ_ne_conj h0 hπ (neg_injective h)

private lemma pair_tendsto_within :
    Tendsto (fun θ : ℝ => (-zθ θ, -conj (zθ θ))) (𝓝[>] 0)
      (𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 / 2 ∧ ‖p.2‖ = 1 / 2 ∧ p.1 ≠ p.2}] ((-1 / 2 : ℂ), (-1 / 2 : ℂ))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨pair_tendsto, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  exact pair_mem_set hθ.1 hθ.2.le

/-- `Q_{k_π}(z_θ, conj z_θ) → 0` as `θ → 0⁺`. -/
private lemma koebe_rot_tendsto :
    Tendsto (fun θ : ℝ => Q (rotate Real.pi koebe) (zθ θ) (conj (zθ θ))) (𝓝[>] 0) (𝓝 0) := by
  have h : (fun θ : ℝ => Q (rotate Real.pi koebe) (zθ θ) (conj (zθ θ))) =
      (fun p : ℂ × ℂ => Q koebe p.1 p.2) ∘ (fun θ : ℝ => (-zθ θ, -conj (zθ θ))) := by
    funext θ
    exact Q_koebe_rot θ
  rw [h]
  exact koebe_tendsto.comp pair_tendsto_within

theorem sec2_koebe_limit_proved :
    Tendsto (fun p : ℂ × ℂ => Q koebe p.1 p.2)
        (𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 / 2 ∧ ‖p.2‖ = 1 / 2 ∧ p.1 ≠ p.2}] ((-1 / 2 : ℂ), (-1 / 2 : ℂ))) (𝓝 0) ∧
      (∀ z : ℂ, rotate Real.pi koebe z = -koebe (-z)) ∧
      Tendsto (fun θ : ℝ => Q (rotate Real.pi koebe) (zθ θ) (conj (zθ θ))) (𝓝[>] 0) (𝓝 0) :=
  ⟨koebe_tendsto, rotate_pi_koebe, koebe_rot_tendsto⟩

end Robinson.Proofs
