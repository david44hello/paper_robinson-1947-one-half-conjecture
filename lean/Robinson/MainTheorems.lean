/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Paper.Statements
public import Robinson.ComputerChecked
public import Robinson.Proofs.CircleToDisc
public import Robinson.Proofs.BidiscSeries
public import Robinson.Proofs.GrunskyExterior
public import Robinson.Proofs.Cells.Lemma48

/-!
# The main theorems

The six theorems of `RegistryChallenge.lean`, with their proofs, and seven more theorems of Sections
3, 5 and 7 on which they rest. Theorem 1.1 comes last, because its proof uses the others.
-/

@[expose] public section

namespace Robinson

open Complex Metric Matrix
open ComplexConjugate

/-- **Proposition 4.1** (small angles). For every `f ∈ 𝒮` and every angle `θ` with
`0 < θ ≤ θ₀ = 2 arcsin(17/40)`: `Re Q_f(z_θ, conj z_θ) ≥ sin²(θ/2)/80`, where `z_θ = e^{iθ/2}/2`.
No hypothesis. -/
theorem proposition_4_1 (f : ℂ → ℂ) (hf : InS f) (θ : ℝ) (h0 : 0 < θ) (hθ : θ ≤ θ₀) :
    Real.sin (θ / 2) ^ 2 / 80 ≤ (Q f (zθ θ) (conj (zθ θ))).re := by
  exact Paper.prop_4_1 PlaneDegree.area_theorem Cells.lemma_4_8 f hf θ h0 hθ

/-- **The objects of Sections 3 and 5 exist.** Every `f ∈ 𝒮` has an odd square root `h`, the
function with `h(s)² = f(s²)`, and `h ∈ 𝒮`. It has Grunsky coefficients `γ`. They are unique and
symmetric, and `γ_nm = 0` for odd `n + m`, so that the Grunsky matrix splits into an odd and an even
block. For every `θ ∈ (0, π]` the compression `O₂` of the odd block is a symmetric `2 × 2` matrix
with operator norm at most `1`. No hypothesis. -/
theorem grunsky_data (f : ℂ → ℂ) (hf : InS f) :
    ∃ h : ℂ → ℂ, IsOddRoot f h ∧ InS h ∧ ∃ γ : ℕ → ℕ → ℂ, IsGrunskyCoeff h γ ∧
      (∀ γ' : ℕ → ℕ → ℂ, IsGrunskyCoeff h γ' → γ' = γ) ∧ (∀ n m : ℕ, γ n m = γ m n) ∧
      (∀ n m : ℕ, (n + m) % 2 = 1 → γ n m = 0) ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → InBall (O2 γ θ) := by
  obtain ⟨h, hh⟩ := Paper.sec3_oddroot_exists f hf
  have hhS := Paper.sec3_oddroot_mem_S f h hf hh
  obtain ⟨γ, hγ, hsymm⟩ := Paper.sec3_grunsky_exists Proofs.bidisc_power_series_proved h hhS
  refine ⟨h, hh, hhS, γ, hγ, fun γ' hγ' => Paper.sec3_grunsky_unique h hhS γ' γ hγ' hγ, hsymm,
    (Paper.sec3_oddroot_parity f h hf hh γ hγ).2, fun θ h0 hπ => ?_⟩
  exact (Paper.sec5_O2_contraction Proofs.grunsky_inequality_proved f h hf hh γ hγ
    θ h0 hπ).2.2.2

/-- **Proposition 5.1.** For every `f ∈ 𝒮` and `θ ∈ (0, π]`: `Q_f(z_θ, conj z_θ) = Q_rel(O₂)`. Here
`h` is the odd square root of `f`, `γ` are its Grunsky coefficients, and `O₂` is the compression of
the odd block to two dimensions. No hypothesis. -/
theorem proposition_5_1 (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ)
    (hγ : IsGrunskyCoeff h γ) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    Q f (zθ θ) (conj (zθ θ)) = Qrel θ (O2 γ θ) := by
  exact Paper.prop_5_1 f h hf hh γ hγ θ h0 hπ

/-- **Proposition 5.2.** Let `Φ` be holomorphic on a neighbourhood of the ball `𝓑` of symmetric
complex `2 × 2` matrices of norm at most `1`. Then `Re Φ` has a minimum over `𝓑`, and it is attained
at a symmetric unitary matrix. No hypothesis. -/
theorem proposition_5_2 (Φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (hΦ : HolomorphicNearBall Φ) :
    ∃ M₀ : Matrix (Fin 2) (Fin 2) ℂ, InBall M₀ ∧ IsSymmUnitary M₀ ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ, InBall M → (Φ M₀).re ≤ (Φ M).re := by
  exact Paper.prop_5_2 Φ hΦ

/-- **Corollary 5.5.** Let `Φ` be holomorphic on a neighbourhood of `𝓑` with `Φ(conj M) = conj Φ(M)`
on `𝓑`. If `Re Φ(M(α, ψ, ω)) > 0` for all `(α, ψ, ω)` in the half chart
`[0, π/2] × [-π/2, π/2] × [-π, π]`, then `Re Φ > 0` on `𝓑`. No hypothesis. -/
theorem corollary_5_5 (Φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (hΦ : HolomorphicNearBall Φ)
    (hsymm : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, InBall M → Φ (mconj M) = conj (Φ M))
    (hpos : ∀ α ψ ω : ℝ, InX α ψ ω → 0 < (Φ (chart α ψ ω)).re) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : InBall M) : 0 < (Φ M).re := by
  exact Paper.cor_5_5 Φ hΦ hsymm hpos M hM

/-- **Proposition 6.1** (large angles). For every `f ∈ 𝒮` and every `θ` between `135°` and `180°`:
`Re Q_f(z_θ, conj z_θ) > 1/2000`.
No hypothesis. -/
theorem proposition_6_1 (f : ℂ → ℂ) (hf : InS f) (θ : ℝ) (h135 : deg 135 ≤ θ) (h180 : θ ≤ deg 180) :
    1 / 2000 < (Q f (zθ θ) (conj (zθ θ))).re := by
  exact Paper.prop_6_1 Proofs.bidisc_power_series_proved
    Proofs.grunsky_inequality_proved f hf θ h135 h180

/-- **Proposition 7.1** (middle angles). For every `f ∈ 𝒮` and every `θ` between `50.3°` and `135°`:
`Re Q_f(z_θ, conj z_θ) > 0`.
Given Lemmas 7.6(i) and 7.6(ii) of the paper, which are checked by computer outside Lean. -/
theorem proposition_7_1 (h76i : Check_7_6_i) (h76ii : Check_7_6_ii) (f : ℂ → ℂ)
    (hf : InS f) (θ : ℝ) (h50 : deg 50.3 ≤ θ) (h135 : θ ≤ deg 135) :
    0 < (Q f (zθ θ) (conj (zθ θ))).re := by
  exact Paper.prop_7_1 Proofs.bidisc_power_series_proved
    Proofs.grunsky_inequality_proved h76i h76ii f hf θ h50 h135

/-- **Lemma 7.3.** For `f ∈ 𝒮` and `θ ∈ (0, π]`, with `s = s_θ`, `t = conj s` and the even block `E`
of the Grunsky matrix of `h`: `U(O₂) = (a_e(s) - a_e(t))ᵀ E (a_e(s) + a_e(t))` and
`R(O₂) = b_e(s)ᵀ E a_e(t) + b_e(t)ᵀ E a_e(s)`. No hypothesis. -/
theorem lemma_7_3 (f h : ℂ → ℂ) (hf : InS f)
    (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) (θ : ℝ) (h0 : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    Ufun θ (O2 γ θ) = bilinf (fun n => aEven (sθ θ) n - aEven (conj (sθ θ)) n) (Eblock γ)
        (fun n => aEven (sθ θ) n + aEven (conj (sθ θ)) n) ∧
      Rfun θ (O2 γ θ) = bilinf (bEven (sθ θ)) (Eblock γ) (aEven (conj (sθ θ))) +
        bilinf (bEven (conj (sθ θ))) (Eblock γ) (aEven (sθ θ)) := by
  exact Paper.lem_7_3 Proofs.bidisc_power_series_proved
    Proofs.grunsky_inequality_proved f h hf hh γ hγ θ h0 hπ

/-- **Lemma 7.4.** For real `λ, μ`, a real symmetric positive definite `4 × 4` matrix `P`, `f ∈ 𝒮`
and `θ ∈ (0, π]`: `|λ iU(O₂) - μ R(O₂)| ≤ C_P(θ)`. No hypothesis. -/
theorem lemma_7_4 (f h : ℂ → ℂ) (hf : InS f)
    (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) (θ : ℝ) (h0 : 0 < θ)
    (hπ : θ ≤ Real.pi) (lam mu : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : P.PosDef) :
    ‖(lam : ℂ) * (I * Ufun θ (O2 γ θ)) - (mu : ℂ) * Rfun θ (O2 γ θ)‖ ≤ CP θ lam mu P := by
  exact Paper.lem_7_4 Proofs.bidisc_power_series_proved
    Proofs.grunsky_inequality_proved f h hf hh γ hγ θ h0 hπ lam mu P hP

/-- **Proposition 7.5, second part.** For every `f ∈ 𝒮` and `θ ∈ (0, π]`, the corrected function `F`
satisfies `Re F(O₂) ≤ Re Q_f(z_θ, conj z_θ)`. The first part of the proposition is not among the
compared theorems. No hypothesis. -/
theorem proposition_7_5_ii (f h : ℂ → ℂ) (hf : InS f)
    (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) (θ : ℝ) (h0 : 0 < θ)
    (hπ : θ ≤ Real.pi) :
    (Ffun θ (O2 γ θ)).re ≤ (Q f (zθ θ) (conj (zθ θ))).re := by
  exact Paper.prop_7_5_ii Proofs.bidisc_power_series_proved
    Proofs.grunsky_inequality_proved f h hf hh γ hγ θ h0 hπ

/-- **Remark 8.2.** Let `f ∈ 𝒮`, `0 < r ≤ 1/2`, `|z| = r` and `w = z e^{iθ}` or `w = z e^{-iθ}` with
`0 < θ ≤ π`. If `θ ≤ θ₀`, then `Re Q_f(z, w) ≥ sin²(θ/2)/80`. If `θ` is at least `135°`, then `Re
Q_f(z, w) > 1/2000`. No hypothesis. -/
theorem remark_8_2 (f : ℂ → ℂ) (hf : InS f) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) (z w : ℂ)
    (hz : ‖z‖ = r) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi)
    (hw : w = z * exp ((θ : ℂ) * I) ∨ w = z * exp (-((θ : ℂ) * I))) :
    (θ ≤ θ₀ → Real.sin (θ / 2) ^ 2 / 80 ≤ (Q f z w).re) ∧
      (deg 135 ≤ θ → 1 / 2000 < (Q f z w).re) := by
  have hnorm : ‖w‖ = r := by
    rcases hw with rfl | rfl
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hz]
    · rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, hz]
  obtain ⟨g, hg, hQ⟩ := Proofs.reduce_to_normal_pair hf hr hr' hz hnorm hw
  rw [hQ]
  refine ⟨fun h1 => proposition_4_1 g hg θ h0 h1,
    fun h135 => proposition_6_1 g hg θ h135 ?_⟩
  rw [Paper.sec8_cover.1]
  exact hπ

/-- **Theorem 1.2.** For every `f ∈ 𝒮`, every `r ∈ (0, 1/2]` and all distinct `z, w` with
`|z| = |w| = r`, the quotient `Q_f(z, w) = 1 + (z f'(z) - w f'(w))/(f(z) - f(w))` has positive real
part.
Given Lemmas 7.6(i) and 7.6(ii) of the paper, which are checked by computer outside Lean. -/
theorem theorem_1_2 (h76i : Check_7_6_i) (h76ii : Check_7_6_ii) (f : ℂ → ℂ) (hf : InS f) (r : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1 / 2) (z w : ℂ)
    (hz : ‖z‖ = r) (hw : ‖w‖ = r) (hzw : z ≠ w) :
    0 < (Q f z w).re := by
  exact Proofs.thm_1_2_from
    proposition_4_1
    (fun f hf θ h1 h2 => proposition_7_1 h76i h76ii f hf θ h1 h2)
    (fun f hf θ h1 h2 => proposition_6_1 f hf θ h1 h2) f hf r hr hr' z w hz hw hzw

/-- **Theorem 1.1.** For every `f ∈ 𝒮` the function `Γ f = (f + z f')/2` is injective on the closed
disc `|z| ≤ 1/2`. The radius `1/2` is sharp: the Koebe function `k(z) = z/(1 - z)²` is in `𝒮`, and
for `1/2 < r ≤ 1` the function `Γ k` is not injective on `|z| < r`.
The first statement is given Lemmas 7.6(i) and 7.6(ii) of the paper, which are checked by computer
outside Lean. The second statement has no hypothesis. -/
theorem theorem_1_1 :
    (Check_7_6_i → Check_7_6_ii →
      ∀ f : ℂ → ℂ, InS f → Set.InjOn (Gam f) (closedBall (0 : ℂ) (1 / 2))) ∧
    InS koebe ∧ ∀ r : ℝ, 1 / 2 < r → r ≤ 1 → ¬ Set.InjOn (Gam koebe) (ball (0 : ℂ) r) := by
  refine ⟨fun h76i h76ii f hf => ?_, Paper.koebe_mem_S,
    fun r hr _ => Paper.prop_2_5.2.2.2 r hr⟩
  exact Proofs.gam_injOn_of_circles f hf fun r hr hr' z w hz hw hzw =>
    theorem_1_2 h76i h76ii f hf r hr hr' z w hz hw hzw

end Robinson
