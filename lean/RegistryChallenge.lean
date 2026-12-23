/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Robinson's (1947) one-half conjecture is true

The definitions and the six compared theorems of the formalization of the paper
https://doi.org/10.5281/zenodo.23953159, with the numbers of version 4. The proofs are open
here and complete in the library `Robinson`, which has the same definitions.

**The question.** Let `𝒮` be the class of functions `f(z) = z + a₂ z² + ⋯` that are holomorphic and
injective in the unit disc. For which radius `r` is `Γ f = (f + z f')/2` injective on `|z| < r` for
every `f ∈ 𝒮`? Robinson conjectured in 1947 that `1/2` is the largest one.

**The answer of the paper.** The conjecture is true, and `Γ f` is even injective on `|z| ≤ 1/2`
(Theorem 1.1). It follows from the positivity of the real part of the quotient `Q_f(z, w)` on every
circle `|z| = |w| = r ≤ 1/2` (Theorem 1.2).

**What is a hypothesis.** The two parts of Lemma 7.6 of the paper, which are checked by computer
outside Lean: `Check_7_6_i` and `Check_7_6_ii`, defined in Section 3 below. Lean has not computed
them. Theorems 1.1 and 1.2 and Proposition 7.1 use them. Propositions 4.1 and 6.1, Remark 8.2 and
the sharpness of the radius have no hypothesis.
-/

@[expose] public section

namespace Robinson

open Complex Metric Matrix
open ComplexConjugate

/-! ## 1. The class `𝒮` and the quotient `Q_f` (Sections 1 and 2) -/

/-- The class `𝒮` (Section 1): `f` is holomorphic and injective on the unit disc `𝔻 = {|z| < 1}`,
with `f(0) = 0` and `f'(0) = 1`, that is `f(z) = z + a₂ z² + a₃ z³ + ⋯` in `𝔻`. -/
structure InS (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  injOn : Set.InjOn f (ball 0 1)
  map_zero : f 0 = 0
  deriv_zero : deriv f 0 = 1

/-- Robinson's operator `Γ f(z) = (f(z) + z f'(z)) / 2` (Section 1). -/
noncomputable def Gam (f : ℂ → ℂ) (z : ℂ) : ℂ := (f z + z * deriv f z) / 2

/-- The quotient `Q_f(z, w) = 1 + (z f'(z) - w f'(w)) / (f(z) - f(w))` (Sections 1 and 2). The paper
uses it for `f ∈ 𝒮` and distinct `z, w ∈ 𝔻`, where `f(z) ≠ f(w)`. -/
noncomputable def Q (f : ℂ → ℂ) (z w : ℂ) : ℂ := 1 + (z * deriv f z - w * deriv f w) / (f z - f w)

/-- The Koebe function `k(z) = z / (1 - z)²` (Section 1). -/
noncomputable def koebe (z : ℂ) : ℂ := z / (1 - z) ^ 2

/-- The point `z_θ = ½ e^{iθ/2}` of the circle `|z| = ½` (Section 2), with `θ` in radians. -/
noncomputable def zθ (θ : ℝ) : ℂ := (1 / 2 : ℂ) * exp (((θ / 2 : ℝ) : ℂ) * I)

/-- The Taylor coefficient `a_n = f⁽ⁿ⁾(0) / n!` of `f` at `0`. -/
noncomputable def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- The angle `θ₀ = 2 arcsin(17/40)` in radians, about `50.3°` (Section 4). -/
noncomputable def θ₀ : ℝ := 2 * Real.arcsin (17 / 40)

/-- The angle of `x` degrees in radians: `x π / 180`. -/
noncomputable def deg (x : ℝ) : ℝ := x * Real.pi / 180

/-! ## 2. The matrix functions of Sections 5 and 7

`θ` is an angle in radians, except in `PhiS` and `PhiP`, and `M` is a complex `2 × 2` matrix. The
paper uses these functions for symmetric `M`. -/

/-- The complex inverse hyperbolic tangent `artanh z = ½ log((1 + z)/(1 - z))` with the principal
logarithm. For `|z| < 1` the quotient `(1 + z)/(1 - z)` has positive real part, and the value is
`∑ zⁿ/n` over the odd `n`. -/
noncomputable def cartanh (z : ℂ) : ℂ := (1 / 2 : ℂ) * log ((1 + z) / (1 - z))

/-- The number `A_o = artanh ½` (Section 5). -/
noncomputable def Ao : ℝ := Real.artanh (1 / 2)

/-- The number `Z_o = artanh z_θ` (Section 5). -/
noncomputable def Zo (θ : ℝ) : ℂ := cartanh (zθ θ)

/-- The coordinate `l₁₁ = √((A_o + Re Z_o)/2)` (Section 5). It is the norm of the real vector `u` in
`a(s) = u + iv`, because `uᵀu = (A_o + Re Z_o)/2`. -/
noncomputable def l11 (θ : ℝ) : ℝ := Real.sqrt ((Ao + (Zo θ).re) / 2)

/-- The coordinate `l₂₁ = (Im Z_o / 2) / l₁₁` (Section 5). It is `uᵀv / |u|`, because
`uᵀv = Im Z_o / 2`. -/
noncomputable def l21 (θ : ℝ) : ℝ := ((Zo θ).im / 2) / l11 θ

/-- The coordinate `l₂₂ = √((A_o - Re Z_o)/2 - l₂₁²)` (Section 5). It is `√(vᵀv - l₂₁²)`, because
`vᵀv = (A_o - Re Z_o)/2`. -/
noncomputable def l22 (θ : ℝ) : ℝ := Real.sqrt ((Ao - (Zo θ).re) / 2 - l21 θ ^ 2)

/-- The vector `ũ = (l₁₁, 0)ᵀ` of coordinates of `u` (Section 5). -/
noncomputable def ut (θ : ℝ) : Fin 2 → ℂ := ![(l11 θ : ℂ), 0]

/-- The vector `ṽ = (l₂₁, l₂₂)ᵀ` of coordinates of `v` (Section 5). -/
noncomputable def vt (θ : ℝ) : Fin 2 → ℂ := ![(l21 θ : ℂ), (l22 θ : ℂ)]

/-- The bilinear form `xᵀ M y`, without complex conjugation. -/
def bil (x : Fin 2 → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ) : ℂ := x ⬝ᵥ (M *ᵥ y)

/-- The number `m_uu = ũᵀ M ũ` (Section 5). -/
noncomputable def cA (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := bil (ut θ) M (ut θ)

/-- The number `m_vv = ṽᵀ M ṽ` (Section 5). -/
noncomputable def cB (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := bil (vt θ) M (vt θ)

/-- The number `m_uv = ũᵀ M ṽ` (Section 5). -/
noncomputable def cC (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := bil (ut θ) M (vt θ)

/-- `ℓ₁ = 2(m_uu - m_vv) + 4i m_uv` (Section 5). -/
noncomputable def ell1 (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  2 * (cA θ M - cB θ M) + 4 * I * cC θ M

/-- `ℓ₂ = 2(m_uu - m_vv) - 4i m_uv` (Section 5). -/
noncomputable def ell2 (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  2 * (cA θ M - cB θ M) - 4 * I * cC θ M

/-- The number `m₊ = m_uu + m_vv` (Section 5). -/
noncomputable def kappa (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := cA θ M + cB θ M

/-- `χ = i tan(θ/4) e^{2m₊}` (Section 5). -/
noncomputable def chi (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  I * (Real.tan (θ / 4) : ℂ) * exp (2 * kappa θ M)

/-- `Q_rel(M) = 1 + (e^{ℓ₁} + e^{ℓ₂})/2 + (e^{ℓ₁} - e^{ℓ₂})(χ + χ⁻¹)/4` (Section 5). -/
noncomputable def Qrel (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  1 + (exp (ell1 θ M) + exp (ell2 θ M)) / 2 +
    (exp (ell1 θ M) - exp (ell2 θ M)) * (chi θ M + (chi θ M)⁻¹) / 4

/-- The symmetric unitary matrix
`M(α, ψ, ω) = e^{iψ} [[e^{iω} cos α, i sin α], [i sin α, e^{-iω} cos α]]` (Lemma 5.3). -/
noncomputable def chart (α ψ ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  exp ((ψ : ℂ) * I) •
    !![exp ((ω : ℂ) * I) * (Real.cos α : ℂ), I * (Real.sin α : ℂ);
       I * (Real.sin α : ℂ), exp (-((ω : ℂ) * I)) * (Real.cos α : ℂ)]

/-- `Δ(M) = iθ/2 - Log(1 + χ) + Log(1 - χ)` with the principal logarithm (Section 7). -/
noncomputable def Delta (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  I * ((θ / 2 : ℝ) : ℂ) - log (1 + chi θ M) + log (1 - chi θ M)

/-- `U(M) = Δ(M) + 4i m_uv` (Section 7). -/
noncomputable def Ufun (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := Delta θ M + 4 * I * cC θ M

/-- `R(M) = Q_rel(M) - e^{ℓ₁} - e^{ℓ₂}` (Section 7). -/
noncomputable def Rfun (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  Qrel θ M - exp (ell1 θ M) - exp (ell2 θ M)

/-- The number `A_e = -½ log ¾` (Section 7). -/
noncomputable def Ae : ℝ := -(1 / 2) * Real.log (3 / 4)

/-- The number `Z_e = -½ log(1 - z²)` at `z = z_θ`, with the principal logarithm (Section 7). -/
noncomputable def Ze (θ : ℝ) : ℂ := -(1 / 2 : ℂ) * log (1 - zθ θ ^ 2)

/-- The number `L_e = ⅓` (Section 7). -/
noncomputable def Le : ℝ := 1 / 3

/-- The number `L_z = z²/(1 - z²)` at `z = z_θ` (Section 7). -/
noncomputable def Lz (θ : ℝ) : ℂ := zθ θ ^ 2 / (1 - zθ θ ^ 2)

/-- The number `M_e = 8/9` (Section 7). -/
noncomputable def Me : ℝ := 8 / 9

/-- The number `M_z = 2z²/(1 - z²)²` at `z = z_θ` (Section 7). -/
noncomputable def Mz (θ : ℝ) : ℂ := 2 * zθ θ ^ 2 / (1 - zθ θ ^ 2) ^ 2

/-- The real `4 × 4` matrix `G(θ) = [[S(A_e, Z_e), S(L_e, L_z)], [S(L_e, L_z), S(M_e, M_z)]]` with
the blocks `S(a, c) = ½ [[a + Re c, Im c], [Im c, a - Re c]]` (Section 7), written out by its
entries. It is the Gram matrix of the real vectors `u_e, v_e, β₀, β₁`. -/
noncomputable def Gram (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) •
    !![Ae + (Ze θ).re, (Ze θ).im, Le + (Lz θ).re, (Lz θ).im;
       (Ze θ).im, Ae - (Ze θ).re, (Lz θ).im, Le - (Lz θ).re;
       Le + (Lz θ).re, (Lz θ).im, Me + (Mz θ).re, (Mz θ).im;
       (Lz θ).im, Le - (Lz θ).re, (Mz θ).im, Me - (Mz θ).re]

/-- The matrix `J₁` of Lemma 7.4. -/
def J1 : Matrix (Fin 4) (Fin 4) ℝ := !![0, -2, 0, 0; -2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The matrix `J₂` of Lemma 7.4. -/
def J2 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, -1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, -1, 0, 0]

/-- The matrix `J = λ J₁ + μ J₂` of Lemma 7.4. -/
def Jmat (lam mu : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := lam • J1 + mu • J2

/-- The matrix `K = ½ (P + J P⁻¹ J)` of Lemma 7.4. -/
noncomputable def Kmat (lam mu : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (P + Jmat lam mu * P⁻¹ * Jmat lam mu)

/-- The number `C_P(θ) = tr(G(θ) K)` of Lemma 7.4. -/
noncomputable def CP (θ lam mu : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  trace (Gram θ * Kmat lam mu P)

/-- The rational matrix `P` that the paper fixes after Lemma 7.4. -/
noncomputable def Pmat : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 10000 : ℝ) •
    !![16946, 3451, -992, 2537;
       3451, 30184, 856, -108;
       -992, 856, 2733, -344;
       2537, -108, -344, 879]

/-- The corrected function `F(M) = Q_rel(M) + (4/5) iU(M) - ½ R(M) - C_P(θ)` of Section 7, where
`C_P(θ)` is taken with `λ = 4/5`, `μ = ½` and the matrix `P` of `Pmat`. -/
noncomputable def Ffun (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  Qrel θ M + (4 / 5 : ℂ) * (I * Ufun θ M) - (1 / 2 : ℂ) * Rfun θ M - (CP θ (4 / 5) (1 / 2) Pmat : ℂ)

/-- `Φ_F(θ, α, ψ, ω) = Re F(M(α, ψ, ω))` (Section 7). Here `θ` is in degrees. -/
noncomputable def PhiS (θdeg α ψ ω : ℝ) : ℝ := (Ffun (deg θdeg) (chart α ψ ω)).re

/-- `Φ_rel(θ, α, ψ, ω) = Re Q_rel(M(α, ψ, ω))` (Section 7). Here `θ` is in degrees. -/
noncomputable def PhiP (θdeg α ψ ω : ℝ) : ℝ := (Qrel (deg θdeg) (chart α ψ ω)).re

/-- `(α, ψ, ω)` lies in the box `𝓧 = [0, π/2] × [-π/2, π/2] × [-π, π]` (Section 7). -/
def InX (α ψ ω : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ Real.pi / 2 ∧ -(Real.pi / 2) ≤ ψ ∧ ψ ≤ Real.pi / 2 ∧ -Real.pi ≤ ω ∧ ω ≤ Real.pi

/-! ## 3. The two parts of Lemma 7.6, which the paper checks by computer -/

/-- Lemma 7.6(i) of the paper, which the paper proves with interval arithmetic (Arb) on five bands
of `θ`. It is not proved in Lean and is a hypothesis of the theorems that use it.
`Φ_F(θ, α, ψ, ω) > 0` for `50.3 ≤ θ ≤ 90`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_i : Prop :=
  ∀ θ : ℝ, 50.3 ≤ θ → θ ≤ 90 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiS θ α ψ ω

/-- Lemma 7.6(ii) of the paper, which the paper proves with interval arithmetic (Arb) on six bands
of `θ`. It is not proved in Lean and is a hypothesis of the theorems that use it.
`Φ_rel(θ, α, ψ, ω) > 0` for `90 ≤ θ ≤ 135`, in degrees, and all `(α, ψ, ω)` in the box `𝓧`. -/
def Check_7_6_ii : Prop :=
  ∀ θ : ℝ, 90 ≤ θ → θ ≤ 135 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiP θ α ψ ω

/-! ## 4. The compared theorems -/

/-- **Theorem 1.1.** For every `f ∈ 𝒮` the function `Γ f = (f + z f')/2` is injective on the closed
disc `|z| ≤ 1/2`. The radius `1/2` is sharp: the Koebe function `k(z) = z/(1 - z)²` is in `𝒮`, and
for `1/2 < r ≤ 1` the function `Γ k` is not injective on `|z| < r`.
The first statement is given Lemmas 7.6(i) and 7.6(ii) of the paper, which are checked by computer
outside Lean. The second statement has no hypothesis. -/
theorem theorem_1_1 :
    (Check_7_6_i → Check_7_6_ii →
      ∀ f : ℂ → ℂ, InS f → Set.InjOn (Gam f) (closedBall (0 : ℂ) (1 / 2))) ∧
    InS koebe ∧ ∀ r : ℝ, 1 / 2 < r → r ≤ 1 → ¬ Set.InjOn (Gam koebe) (ball (0 : ℂ) r) := by
  sorry

/-- **Theorem 1.2.** For every `f ∈ 𝒮`, every `r ∈ (0, 1/2]` and all distinct `z, w` with
`|z| = |w| = r`, the quotient `Q_f(z, w) = 1 + (z f'(z) - w f'(w))/(f(z) - f(w))` has positive real
part.
Given Lemmas 7.6(i) and 7.6(ii) of the paper, which are checked by computer outside Lean. -/
theorem theorem_1_2 (h76i : Check_7_6_i) (h76ii : Check_7_6_ii) (f : ℂ → ℂ) (hf : InS f) (r : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1 / 2) (z w : ℂ)
    (hz : ‖z‖ = r) (hw : ‖w‖ = r) (hzw : z ≠ w) :
    0 < (Q f z w).re := by
  sorry

/-- **Proposition 4.1** (small angles). For every `f ∈ 𝒮` and every angle `θ` with
`0 < θ ≤ θ₀ = 2 arcsin(17/40)`: `Re Q_f(z_θ, conj z_θ) ≥ sin²(θ/2)/80`, where `z_θ = e^{iθ/2}/2`.
No hypothesis. -/
theorem proposition_4_1 (f : ℂ → ℂ) (hf : InS f) (θ : ℝ) (h0 : 0 < θ) (hθ : θ ≤ θ₀) :
    Real.sin (θ / 2) ^ 2 / 80 ≤ (Q f (zθ θ) (conj (zθ θ))).re := by
  sorry

/-- **Proposition 6.1** (large angles). For every `f ∈ 𝒮` and every `θ` between `135°` and `180°`:
`Re Q_f(z_θ, conj z_θ) > 1/2000`.
No hypothesis. -/
theorem proposition_6_1 (f : ℂ → ℂ) (hf : InS f) (θ : ℝ) (h135 : deg 135 ≤ θ) (h180 : θ ≤ deg 180) :
    1 / 2000 < (Q f (zθ θ) (conj (zθ θ))).re := by
  sorry

/-- **Proposition 7.1** (middle angles). For every `f ∈ 𝒮` and every `θ` between `50.3°` and `135°`:
`Re Q_f(z_θ, conj z_θ) > 0`.
Given Lemmas 7.6(i) and 7.6(ii) of the paper, which are checked by computer outside Lean. -/
theorem proposition_7_1 (h76i : Check_7_6_i) (h76ii : Check_7_6_ii) (f : ℂ → ℂ)
    (hf : InS f) (θ : ℝ) (h50 : deg 50.3 ≤ θ) (h135 : θ ≤ deg 135) :
    0 < (Q f (zθ θ) (conj (zθ θ))).re := by
  sorry

/-- **Remark 8.2.** Let `f ∈ 𝒮`, `0 < r ≤ 1/2`, `|z| = r` and `w = z e^{iθ}` or `w = z e^{-iθ}` with
`0 < θ ≤ π`. If `θ ≤ θ₀`, then `Re Q_f(z, w) ≥ sin²(θ/2)/80`. If `θ` is at least `135°`, then `Re
Q_f(z, w) > 1/2000`. No hypothesis. -/
theorem remark_8_2 (f : ℂ → ℂ) (hf : InS f) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) (z w : ℂ)
    (hz : ‖z‖ = r) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi)
    (hw : w = z * exp ((θ : ℂ) * I) ∨ w = z * exp (-((θ : ℂ) * I))) :
    (θ ≤ θ₀ → Real.sin (θ / 2) ^ 2 / 80 ≤ (Q f z w).re) ∧
      (deg 135 ≤ θ → 1 / 2000 < (Q f z w).re) := by
  sorry

end Robinson
