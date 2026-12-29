/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Basic
public import Robinson.Defs.Objects
public import Robinson.Defs.Far
public import Robinson.Defs.Near
public import Robinson.Defs.Grunsky
public import Robinson.Defs.NearP
public import Robinson.OtherFacts
public import Robinson.ComputerChecked
public import Robinson.Proofs.Sec2Basic
public import Robinson.Proofs.Normalize
public import Robinson.Proofs.Koebe
public import Robinson.Proofs.Arith
public import Robinson.Proofs.Connector
public import Robinson.Proofs.Sec3Local
public import Robinson.Proofs.Chart
public import Robinson.Proofs.Sec4Elem
public import Robinson.Proofs.Sec7Hol
public import Robinson.Proofs.Sec2Rest
public import Robinson.Proofs.Takagi
public import Robinson.Proofs.Sec4Hat
public import Robinson.Proofs.FromLayer
public import Robinson.Proofs.Sec7Lin
public import Robinson.Proofs.Sec6Values
public import Robinson.Proofs.Assembly
public import Robinson.Proofs.Sec5Finite
public import Robinson.Proofs.GrunskyIneq
public import Robinson.Proofs.Sec6Bounds
public import Robinson.Proofs.OddRootGram
public import Robinson.Proofs.GrunskyExist
public import Robinson.Proofs.Lem31
public import Robinson.Proofs.Lem43
public import Robinson.Proofs.Sec5G
public import Robinson.Proofs.Prop41
public import Robinson.Proofs.Sec7G
public import Robinson.Proofs.Sec6G
public import Robinson.Proofs.LamNonneg
public import Robinson.Proofs.NearP_A
public import Robinson.Proofs.Lem44ii
public import Robinson.Proofs.Majorants
public import Robinson.Proofs.FirstVar
public import Robinson.Proofs.Lem44iii
public import Robinson.Proofs.NearP_C
public import Robinson.Proofs.SigmaPos
public import Robinson.Proofs.NearP_D
public import Robinson.Proofs.GammaUnique
public import Robinson.Proofs.Sec6PhiD
public import Robinson.Proofs.SmallFacts
public import Robinson.Proofs.FarChecks

/-!
# The statements of the paper

The theorems, propositions and lemmas of the paper "Robinson's (1947) one-half conjecture is true",
and single steps of its proofs, in the order of the sections. Lemmas 6.2 and 6.4 are in
`Robinson.Proofs.FarChecks`. The proofs are in the modules `Robinson.Proofs`.

Each part of Lemma 7.6 is a hypothesis (`h : Check...`), and in Lemma 4.4(ii) de Branges' theorem. Four more
hypotheses of the theorems in this file are proved in the library, and `MainTheorems.lean` puts the proofs in:
`AreaTheorem` in `PlaneDegree/AreaAndGrunsky.lean`, `GrunskyInequalityS` in `Proofs/GrunskyExterior.lean`,
`BidiscPowerSeries` in `Proofs/BidiscSeries.lean`, and Lemma 4.8 in `Proofs/Cells/Lemma48.lean`. The theorems
whose names end in `_from_layer` are single steps of proofs in the paper, written as implications.
Theorems 1.1 and 1.2 and Remark 8.2 are in `MainTheorems.lean`.
-/

@[expose] public section

namespace Robinson.Paper

open Robinson Complex Metric Filter Topology
open ComplexConjugate
open scoped Matrix

/-! ## Section 1 (introduction) -/

/-- Section 1: `Γ f(z) = ½ (z f(z))'` at every point `z` where `f` is differentiable. -/
theorem intro_gamma_deriv (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℂ f z) :
    Gam f z = (1 / 2 : ℂ) * deriv (fun x => x * f x) z := Proofs.intro_gamma_deriv_proved f z hf

/-- Section 1: for `f ∈ 𝒮` the operator `Γ` multiplies the coefficient `a_n` by `(n+1)/2`, for every `n`. -/
theorem intro_gamma_coeff (f : ℂ → ℂ) (hf : InS f) (n : ℕ) :
    coeff (Gam f) n = ((n : ℂ) + 1) / 2 * coeff f n := Proofs.intro_gamma_coeff_proved f hf n

/-- Section 1: Robinson writes `H = (zG)'`, which is `2 Γ G`. The factor does not matter: on every set `U` the function
`2 Γ f` is injective if and only if `Γ f` is injective. -/
theorem intro_factor_two (f : ℂ → ℂ) (U : Set ℂ) :
    Set.InjOn (fun z => 2 * Gam f z) U ↔ Set.InjOn (Gam f) U := Proofs.intro_factor_two_proved f U

/-- Section 1: the derivative of `Γ k` vanishes at `z = -½`, a point of the circle `|z| = ½`. Here `k` is the Koebe
function. -/
theorem intro_koebe_critical_on_circle :
    ‖(-1 / 2 : ℂ)‖ = 1 / 2 ∧ deriv (Gam koebe) (-1 / 2) = 0 := Proofs.intro_koebe_critical_on_circle_proved

/-- The angle `θ₀ = 2 arcsin(17/40)` is about `50.30°`: `50.295° < θ₀ < 50.305°`. -/
theorem intro_theta0_approx : deg 50.295 < θ₀ ∧ θ₀ < deg 50.305 := Proofs.intro_theta0_approx_proved

/-! ## Section 2 (reduction to pairs of points on the circle `|z| = ½`) -/

/-- Section 2: for `f ∈ 𝒮` and distinct points `z, w ∈ 𝔻` we have `f(z) ≠ f(w)`. -/
theorem sec2_f_ne (f : ℂ → ℂ) (hf : InS f) (z w : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1)
    (hzw : z ≠ w) : f z ≠ f w := Proofs.sec2_f_ne_proved f hf z w hz hw hzw

/-- Section 2: the quotient `Q_f` is symmetric in `z` and `w`, for every `f`, `z` and `w`. -/
theorem sec2_Q_symm (f : ℂ → ℂ) (z w : ℂ) : Q f z w = Q f w z := Proofs.sec2_Q_symm_proved f z w

/-- Lemma 2.1: for `f ∈ 𝒮` and distinct `z, w ∈ 𝔻`, `Γ f(z) - Γ f(w) = ½ (f(z) - f(w)) Q_f(z, w)`. In particular
`Γ f(z) = Γ f(w)` if and only if `Q_f(z, w) = 0`. -/
theorem lem_2_1 (f : ℂ → ℂ) (hf : InS f) (z w : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1)
    (hzw : z ≠ w) :
    Gam f z - Gam f w = (1 / 2 : ℂ) * (f z - f w) * Q f z w ∧ (Gam f z = Gam f w ↔ Q f z w = 0) :=
  Proofs.lem_2_1_proved f hf z w hz hw hzw

/-- Lemma 2.3, rotation: for `f ∈ 𝒮` and real `φ` the rotation `f_φ(z) = e^{-iφ} f(e^{iφ} z)` belongs to `𝒮`, and
`Q_{f_φ}(z, w) = Q_f(e^{iφ} z, e^{iφ} w)` for all `z, w ∈ 𝔻`. -/
theorem lem_2_3_rot (f : ℂ → ℂ) (hf : InS f) (φ : ℝ) :
    InS (rotate φ f) ∧ ∀ z w : ℂ, z ∈ ball (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 →
      Q (rotate φ f) z w = Q f (exp ((φ : ℂ) * I) * z) (exp ((φ : ℂ) * I) * w) := Proofs.lem_2_3_rot_proved f hf φ

/-- Lemma 2.3, dilation: for `f ∈ 𝒮` and `0 < r ≤ ½` the dilation `F(u) = f(2ru)/(2r)` belongs to `𝒮`, and
`Q_F(z, w) = Q_f(2rz, 2rw)` for all `z, w ∈ 𝔻`. -/
theorem lem_2_3_dil (f : ℂ → ℂ) (hf : InS f) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    InS (dilate r f) ∧ ∀ z w : ℂ, z ∈ ball (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 →
      Q (dilate r f) z w = Q f (2 * (r : ℂ) * z) (2 * (r : ℂ) * w) := Proofs.lem_2_3_dil_proved f hf r hr hr'

/-- Section 2: two distinct points `z, w` of the circle `|z| = ½` have an angular distance `θ ∈ (0, π]`. After a change
of names they are `½ e^{i(φ + θ/2)}` and `½ e^{i(φ - θ/2)}` for some real `φ`, and `Q_f(z, w) = Q_{f_φ}(z_θ, conj z_θ)`
for every `f ∈ 𝒮`. -/
theorem sec2_pair_normal_form (z w : ℂ) (hz : ‖z‖ = 1 / 2) (hw : ‖w‖ = 1 / 2) (hzw : z ≠ w) :
    ∃ φ θ : ℝ, 0 < θ ∧ θ ≤ Real.pi ∧
      ((z = (1 / 2 : ℂ) * exp (((φ + θ / 2 : ℝ) : ℂ) * I) ∧ w = (1 / 2 : ℂ) * exp (((φ - θ / 2 : ℝ) : ℂ) * I)) ∨
        (w = (1 / 2 : ℂ) * exp (((φ + θ / 2 : ℝ) : ℂ) * I) ∧ z = (1 / 2 : ℂ) * exp (((φ - θ / 2 : ℝ) : ℂ) * I))) ∧
      ∀ f : ℂ → ℂ, InS f → Q f z w = Q (rotate φ f) (zθ θ) (conj (zθ θ)) :=
  Proofs.sec2_pair_normal_form_proved z w hz hw hzw

/-- Section 2: the values of `Q_f` on pairs of distinct points of the circle `|z| = ½`, over all `f ∈ 𝒮`, are exactly
the values `Q_f(z_θ, conj z_θ)` over all `f ∈ 𝒮` and `0 < θ ≤ π`. -/
theorem sec2_values_eq :
    {v : ℂ | ∃ f : ℂ → ℂ, InS f ∧ ∃ z w : ℂ, ‖z‖ = 1 / 2 ∧ ‖w‖ = 1 / 2 ∧ z ≠ w ∧ v = Q f z w} =
      {v : ℂ | ∃ f : ℂ → ℂ, InS f ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ Real.pi ∧ v = Q f (zθ θ) (conj (zθ θ))} :=
  Proofs.sec2_values_eq_proved

/-- The Koebe function belongs to `𝒮`. -/
theorem koebe_mem_S : InS koebe := Proofs.koebe_mem_S_proved

/-- Proposition 2.5: for the Koebe function `k(z) = z/(1-z)²` and `z ∈ 𝔻`, `Γ k(z) = z/(1-z)³` and
`(Γ k)'(z) = (1 + 2z)/(1-z)⁴`. Hence `(Γ k)'(-½) = 0`, and `Γ k` is not injective on the disc `|z| < r` for any `r >
½`. -/
theorem prop_2_5 :
    (∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → Gam koebe z = z / (1 - z) ^ 3) ∧
      (∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → deriv (Gam koebe) z = (1 + 2 * z) / (1 - z) ^ 4) ∧
      deriv (Gam koebe) (-1 / 2) = 0 ∧
      ∀ r : ℝ, 1 / 2 < r → ¬ Set.InjOn (Gam koebe) (ball (0 : ℂ) r) := Proofs.prop_2_5_proved

/-- Section 2: as `z` and `w` tend to `-½` along the circle `|z| = ½`, `Q_k(z, w)` tends to `0`. In the normal position
`(z_θ, conj z_θ)` this happens for the rotation `k_π(z) = -k(-z)` as `θ → 0`. -/
theorem sec2_koebe_limit :
    Tendsto (fun p : ℂ × ℂ => Q koebe p.1 p.2)
        (𝓝[{p : ℂ × ℂ | ‖p.1‖ = 1 / 2 ∧ ‖p.2‖ = 1 / 2 ∧ p.1 ≠ p.2}] ((-1 / 2 : ℂ), (-1 / 2 : ℂ))) (𝓝 0) ∧
      (∀ z : ℂ, rotate Real.pi koebe z = -koebe (-z)) ∧
      Tendsto (fun θ : ℝ => Q (rotate Real.pi koebe) (zθ θ) (conj (zθ θ))) (𝓝[>] 0) (𝓝 0) :=
  Proofs.sec2_koebe_limit_proved

/-! ## Section 3 (classical tools) -/

/-- Section 3: `f'(a) ≠ 0` for `f ∈ 𝒮` and every `a ∈ 𝔻`. -/
theorem sec3_deriv_ne_zero (f : ℂ → ℂ) (hf : InS f) (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) : deriv f a ≠ 0 :=
  Proofs.sec3_deriv_ne_zero_proved f hf a ha

/-- Section 3: for `f ∈ 𝒮` and `a ∈ 𝔻` the Koebe transform `f_a` belongs to `𝒮`. -/
theorem sec3_koebe_transform_mem_S (f : ℂ → ℂ) (hf : InS f) (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    InS (koebeTransform f a) := Proofs.sec3_koebe_transform_mem_S_proved f hf a ha

/-- Section 3: for `g ∈ 𝒮` the quotient `(g(s) - g(t))/(s - t)`, with the value `g'(s)` when `s = t`, has no zero on
`𝔻 × 𝔻`. The quotient `g(s)/s`, with the value `g'(0)` at `s = 0`, has no zero on `𝔻`. At the origin both have the value
`g'(0) = 1`. -/
theorem sec3_kernel_nonvanishing (g : ℂ → ℂ) (hg : InS g) :
    (∀ s t : ℂ, s ∈ ball (0 : ℂ) 1 → t ∈ ball (0 : ℂ) 1 →
      (if s = t then deriv g s else (g s - g t) / (s - t)) ≠ 0) ∧ deriv g 0 = 1 ∧
      ∀ s : ℂ, s ∈ ball (0 : ℂ) 1 → (if s = 0 then deriv g 0 else g s / s) ≠ 0 :=
  Proofs.sec3_kernel_nonvanishing_proved g hg

/-- Section 3: every `g ∈ 𝒮` has Grunsky coefficients, and `γ_{nm} = γ_{mn}`. The power series on the bidisc is a
hypothesis. -/
theorem sec3_grunsky_exists (hB : BidiscPowerSeries) (g : ℂ → ℂ) (hg : InS g) :
    ∃ γ : ℕ → ℕ → ℂ, IsGrunskyCoeff g γ ∧ ∀ n m : ℕ, γ n m = γ m n := Proofs.sec3_grunsky_exists_proved hB g hg

/-- Section 3: the Grunsky coefficients of `g ∈ 𝒮` are unique. -/
theorem sec3_grunsky_unique (g : ℂ → ℂ) (hg : InS g) (γ γ' : ℕ → ℕ → ℂ) (h : IsGrunskyCoeff g γ)
    (h' : IsGrunskyCoeff g γ') : γ = γ' := Proofs.sec3_grunsky_unique_proved g hg γ γ' h h'

/-- Section 3: for all `x, y ∈ ℓ²`, `|xᵀ C(g) y| ≤ ‖x‖ ‖y‖`. The sums in the bilinear form converge. The strong Grunsky
inequality is a hypothesis. -/
theorem sec3_cauchy (hG : GrunskyInequalityS) (g : ℂ → ℂ) (hg : InS g) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff g γ)
    (x y : ℕ → ℂ) (hx : Summable fun n => ‖x n‖ ^ 2) (hy : Summable fun n => ‖y n‖ ^ 2) :
    (∀ n, Summable fun m => Cmat γ n m * y m) ∧ Summable (fun n => x n * ∑' m, Cmat γ n m * y m) ∧
      ‖bilinf x (Cmat γ) y‖ ≤ Real.sqrt (∑' n, ‖x n‖ ^ 2) * Real.sqrt (∑' n, ‖y n‖ ^ 2) :=
  Proofs.sec3_cauchy_proved hG g hg γ hγ x y hx hy

open Classical in
/-- Section 3: the same bound holds for every principal block of `C(g)`, that is the rows and columns in a set `S`, and
for every matrix `Vᵀ C(g) V` with `V` of `k` orthonormal columns in `ℓ²`. The strong Grunsky inequality is a
hypothesis. -/
theorem sec3_blocks_compressions (hG : GrunskyInequalityS) (g : ℂ → ℂ) (hg : InS g) (γ : ℕ → ℕ → ℂ)
    (hγ : IsGrunskyCoeff g γ) :
    (∀ (S : Set ℕ) (x y : ℕ → ℂ), Summable (fun n => ‖x n‖ ^ 2) → Summable (fun n => ‖y n‖ ^ 2) →
      ‖bilinf x (fun n m => if n ∈ S ∧ m ∈ S then Cmat γ n m else 0) y‖ ≤
        Real.sqrt (∑' n, ‖x n‖ ^ 2) * Real.sqrt (∑' n, ‖y n‖ ^ 2)) ∧
    ∀ (k : ℕ) (V : ℕ → Fin k → ℂ),
      (∀ i j : Fin k, HasSum (fun n => conj (V n i) * V n j) (if i = j then 1 else 0)) →
      ∀ x y : Fin k → ℂ, ‖∑ i, ∑ j, x i * bilinf (fun n => V n i) (Cmat γ) (fun n => V n j) * y j‖ ≤
        Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2) := Proofs.sec3_blocks_compressions_proved hG g hg γ hγ

/-- Section 3: every `f ∈ 𝒮` has an odd square root `h`, with `h(s)² = f(s²)`. -/
theorem sec3_oddroot_exists (f : ℂ → ℂ) (hf : InS f) : ∃ h : ℂ → ℂ, IsOddRoot f h :=
  Proofs.sec3_oddroot_exists_proved f hf

/-- Section 3: the odd square root `h` of `f ∈ 𝒮` belongs to `𝒮`. -/
theorem sec3_oddroot_mem_S (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) : InS h :=
  Proofs.sec3_oddroot_mem_S_proved f h hf hh

/-- Section 3: because `h` is odd, `K_h(-s, -t) = K_h(s, t)`, and so `γ_{nm}(h) = 0` when `n + m` is odd. -/
theorem sec3_oddroot_parity (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ)
    (hγ : IsGrunskyCoeff h γ) :
    (∀ s t : ℂ, s ∈ ball (0 : ℂ) 1 → t ∈ ball (0 : ℂ) 1 → kser γ (-s) (-t) = kser γ s t) ∧
      ∀ n m : ℕ, (n + m) % 2 = 1 → γ n m = 0 := Proofs.sec3_oddroot_parity_proved f h hf hh γ hγ

/-- Section 3: the Grunsky matrix of `h` is the sum of the block `O` of odd indices and the block `E` of even indices.
Both are symmetric, and every finite section of each has norm at most `1`. The strong Grunsky inequality is a
hypothesis. -/
theorem sec3_OE_contractions (hG : GrunskyInequalityS) (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h)
    (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) :
    (∀ n m : ℕ, Oblock γ n m = Oblock γ m n) ∧ (∀ n m : ℕ, Eblock γ n m = Eblock γ m n) ∧
      (∀ n m : ℕ, Cmat γ n m = Oblock γ n m + Eblock γ n m) ∧
      ∀ (N : ℕ) (x y : ℕ → ℂ),
        ‖∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, x n * Oblock γ n m * y m‖ ≤
            Real.sqrt (∑ n ∈ Finset.range N, ‖x n‖ ^ 2) * Real.sqrt (∑ m ∈ Finset.range N, ‖y m‖ ^ 2) ∧
          ‖∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, x n * Eblock γ n m * y m‖ ≤
            Real.sqrt (∑ n ∈ Finset.range N, ‖x n‖ ^ 2) * Real.sqrt (∑ m ∈ Finset.range N, ‖y m‖ ^ 2) :=
  Proofs.sec3_OE_contractions_proved_from sec3_grunsky_unique hG f h hf hh γ hγ

/-- Section 3: `∑ γ_{nm}(h) sⁿ tᵐ` over odd `n, m` is `a(s)ᵀ O a(t)`, and over even `n, m` it is `a_e(s)ᵀ E a_e(t)`. -/
theorem sec3_block_sums (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ)
    (s t : ℂ) (hs : s ∈ ball (0 : ℂ) 1) (ht : t ∈ ball (0 : ℂ) 1) :
    HasSum (fun nm : ℕ × ℕ => if nm.1 % 2 = 1 ∧ nm.2 % 2 = 1 then γ nm.1 nm.2 * s ^ nm.1 * t ^ nm.2 else 0)
        (bilinf (aOdd s) (Oblock γ) (aOdd t)) ∧
      HasSum (fun nm : ℕ × ℕ => if nm.1 % 2 = 0 ∧ nm.2 % 2 = 0 then γ nm.1 nm.2 * s ^ nm.1 * t ^ nm.2 else 0)
        (bilinf (aEven s) (Eblock γ) (aEven t)) := Proofs.sec3_block_sums_proved f h hf hh γ hγ s t hs ht

/-- Section 3: for `f ∈ 𝒮` the function `p(z) = z f'(z)/f(z)` is holomorphic on `𝔻`, has no zero in `𝔻`, and equals `1`
at `z = 0`. -/
theorem sec3_p_ne_zero (f : ℂ → ℂ) (hf : InS f) :
    DifferentiableOn ℂ (pfun f) (ball (0 : ℂ) 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, pfun f z ≠ 0) ∧ pfun f 0 = 1 :=
  Proofs.sec3_p_ne_zero_proved f hf

/-- Lemma 3.1(i): `2 a(s)ᵀ O a(t) = K_h(s, t) - K_h(s, -t)`, and for `s ≠ ±t`
`exp(2 a(s)ᵀ O a(t)) = ((h(s) - h(t))/(h(s) + h(t))) · ((s + t)/(s - t))`. -/
theorem lem_3_1_i (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ)
    (s t : ℂ) (hs : s ∈ ball (0 : ℂ) 1) (ht : t ∈ ball (0 : ℂ) 1) :
    2 * bilinf (aOdd s) (Oblock γ) (aOdd t) = kser γ s t - kser γ s (-t) ∧
      (s ≠ t → s ≠ -t →
        exp (2 * bilinf (aOdd s) (Oblock γ) (aOdd t)) = (h s - h t) / (h s + h t) * ((s + t) / (s - t))) :=
  Proofs.lem_3_1_i_proved f h hf hh γ hγ s t hs ht

/-- Lemma 3.1(ii): `2 a_e(s)ᵀ E a_e(t) = K_h(s, t) + K_h(s, -t) = K_f(s², t²)`. Here `γf` are the Grunsky coefficients
of `f`. -/
theorem lem_3_1_ii (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) (γ γf : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ)
    (hγf : IsGrunskyCoeff f γf) (s t : ℂ) (hs : s ∈ ball (0 : ℂ) 1) (ht : t ∈ ball (0 : ℂ) 1) :
    2 * bilinf (aEven s) (Eblock γ) (aEven t) = kser γ s t + kser γ s (-t) ∧
      kser γ s t + kser γ s (-t) = kser γf (s ^ 2) (t ^ 2) := Proofs.lem_3_1_ii_proved f h hf hh γ γf hγ hγf s t hs ht

/-- Lemma 3.1(iii): `log p(s²) = 2 a(s)ᵀ O a(s)` with the logarithm that vanishes at `0`. In detail: the function
`s ↦ 2 a(s)ᵀ O a(s)` is continuous on `𝔻`, vanishes at `0`, and its exponential is `p(s²)`. -/
theorem lem_3_1_iii (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) :
    ContinuousOn (fun s => 2 * bilinf (aOdd s) (Oblock γ) (aOdd s)) (ball (0 : ℂ) 1) ∧
      2 * bilinf (aOdd 0) (Oblock γ) (aOdd 0) = 0 ∧
      ∀ s ∈ ball (0 : ℂ) 1, exp (2 * bilinf (aOdd s) (Oblock γ) (aOdd s)) = pfun f (s ^ 2) :=
  Proofs.lem_3_1_iii_proved f h hf hh γ hγ

/-- Section 3: the even block is the Grunsky matrix of `f`, that is `E_{2n,2m} = √(nm) γ_{nm}(f)`, and
`K_f(z, w) = α(z)ᵀ C(f) α(w)` for `z, w ∈ 𝔻`. -/
theorem eq_Kf (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) (γ γf : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ)
    (hγf : IsGrunskyCoeff f γf) :
    (∀ n m : ℕ, Eblock γ (2 * n) (2 * m) = Cmat γf n m) ∧
      ∀ z w : ℂ, z ∈ ball (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 →
        kser γf z w = bilinf (alphaV z) (Cmat γf) (alphaV w) := Proofs.eq_Kf_proved f h hf hh γ γf hγ hγf

/-- Section 3: on `|s|² = ½`, with `z = s²`: `‖a(s)‖² = artanh ½`, `a(s)ᵀ a(s) = artanh z`, `‖a_e(s)‖² = -½ log ¾` and
`a_e(s)ᵀ a_e(s) = -½ log(1 - z²)`. -/
theorem eq_gram (s : ℂ) (hs : ‖s‖ ^ 2 = 1 / 2) :
    HasSum (fun n => ‖aOdd s n‖ ^ 2) Ao ∧ HasSum (fun n => aOdd s n ^ 2) (cartanh (s ^ 2)) ∧
      HasSum (fun n => ‖aEven s n‖ ^ 2) Ae ∧
      HasSum (fun n => aEven s n ^ 2) (-(1 / 2 : ℂ) * log (1 - (s ^ 2) ^ 2)) := Proofs.eq_gram_proved s hs

/-! ## Section 4 (small angles): the statements without power series -/

/-- Section 4, the pair seen from its midpoint: for `θ ∈ (0, π]`, `τ = ½ cos(θ/2)` and `y = ½ sin(θ/2)` we have
`z_θ = τ + iy` and `τ² + y² = ¼`. The rotation of Lemma 2.3 with `φ = π` is `g(z) = -f(-z)`, and
`Q_f(z_θ, conj z_θ) = Q_g(-τ - iy, -τ + iy)`. Moreover `sin²(θ/2)/80 = y²/20`, and `θ ≤ θ₀` if and only if `y ≤ y₀`. -/
theorem sec4_midpoint (f : ℂ → ℂ) (hf : InS f) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    zθ θ = ((Real.cos (θ / 2) / 2 : ℝ) : ℂ) + ((Real.sin (θ / 2) / 2 : ℝ) : ℂ) * I ∧
      (Real.cos (θ / 2) / 2) ^ 2 + (Real.sin (θ / 2) / 2) ^ 2 = 1 / 4 ∧
      (∀ z : ℂ, rotate Real.pi f z = -f (-z)) ∧
      Q f (zθ θ) (conj (zθ θ)) =
        Q (rotate Real.pi f) (-((Real.cos (θ / 2) / 2 : ℝ) : ℂ) - ((Real.sin (θ / 2) / 2 : ℝ) : ℂ) * I)
          (-((Real.cos (θ / 2) / 2 : ℝ) : ℂ) + ((Real.sin (θ / 2) / 2 : ℝ) : ℂ) * I) ∧
      Real.sin (θ / 2) ^ 2 / 80 = (Real.sin (θ / 2) / 2) ^ 2 / 20 ∧ (θ ≤ θ₀ ↔ Real.sin (θ / 2) / 2 ≤ y0) :=
  Proofs.sec4_midpoint_proved f hf θ h0 hπ

/-- Section 4: Proposition 4.1 is equivalent to `Re Q_f(-τ + iy, -τ - iy) ≥ y²/20` for all `f ∈ 𝒮` and
`0 < y ≤ y₀ = 17/80`, where `τ = √(¼ - y²)`. -/
theorem sec4_goal_equiv :
    (∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        Real.sin (θ / 2) ^ 2 / 80 ≤ (Q f (zθ θ) (conj (zθ θ))).re) ↔
      ∀ f : ℂ → ℂ, InS f → ∀ y : ℝ, 0 < y → y ≤ y0 →
        y ^ 2 / 20 ≤ (Q f (-((Real.sqrt (1 / 4 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)
          (-((Real.sqrt (1 / 4 - y ^ 2) : ℝ) : ℂ) - (y : ℂ) * I)).re := Proofs.sec4_goal_equiv_proved

/-- Section 4: for `0 < y ≤ y₀` and `τ = √(¼ - y²)` we have `τ² ≥ 1311/6400 > (9/20)²`, so `9/20 < τ < ½`. Moreover
`Ψ = 1 - τ² ∈ [¾, 1]` and `τ₁ = τ/Ψ ≤ ⅔`. -/
theorem sec4_tau_bounds (y : ℝ) (hy : 0 < y) (hy0 : y ≤ y0) :
    1311 / 6400 ≤ Real.sqrt (1 / 4 - y ^ 2) ^ 2 ∧ (9 / 20 : ℝ) ^ 2 < 1311 / 6400 ∧
      9 / 20 < Real.sqrt (1 / 4 - y ^ 2) ∧ Real.sqrt (1 / 4 - y ^ 2) < 1 / 2 ∧
      3 / 4 ≤ vτ (Real.sqrt (1 / 4 - y ^ 2)) ∧ vτ (Real.sqrt (1 / 4 - y ^ 2)) ≤ 1 ∧
      βτ (Real.sqrt (1 / 4 - y ^ 2)) ≤ 2 / 3 := Proofs.sec4_tau_bounds_proved y hy hy0

/-- Section 4: for `f ∈ 𝒮` and `9/20 < τ < ½` the Koebe transform `f_{-τ}` belongs to `𝒮`, and its second coefficient
`A` satisfies `|A| ≤ 2`. For `c = A/2` this gives `|c| ≤ 1`, `ϰ = 2(1 - Re c) ∈ [0, 4]` and `η = 1 - |c|² ∈ [0, 1]`. The
area theorem is a hypothesis. The paper cites `|A| ≤ 2` as Bieberbach's inequality. -/
theorem sec4_c_bounds (hArea : AreaTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 < τ) (h2 : τ < 1 / 2) :
    InS (koebeTransform f (-(τ : ℂ))) ∧ ‖coeff (koebeTransform f (-(τ : ℂ))) 2‖ ≤ 2 ∧
      ‖coeff (koebeTransform f (-(τ : ℂ))) 2 / 2‖ ≤ 1 ∧
      0 ≤ edef (coeff (koebeTransform f (-(τ : ℂ))) 2 / 2) ∧ edef (coeff (koebeTransform f (-(τ : ℂ))) 2 / 2) ≤ 4 ∧
      0 ≤ etadef (coeff (koebeTransform f (-(τ : ℂ))) 2 / 2) ∧
      etadef (coeff (koebeTransform f (-(τ : ℂ))) 2 / 2) ≤ 1 := 
  Proofs.sec4_c_bounds_proved f hf τ h1 h2 (Proofs.cOf_norm_le hArea hf h1.le h2)

/-- Section 4: for `|c| ≤ 1` we have `η ≤ ϰ - ϰ²/4`, and `ϰ = 0` forces `c = 1` and `η = 0`. -/
theorem sec4_eta_le (c : ℂ) (hc : ‖c‖ ≤ 1) :
    etadef c ≤ edef c - edef c ^ 2 / 4 ∧ (edef c = 0 → c = 1 ∧ etadef c = 0) := Proofs.sec4_eta_le_proved c hc

/-- Section 4: for `|c| ≤ 1` and `c ≠ 1` we have `ϰ > 0`, and `ρ = η/ϰ` satisfies `0 ≤ ρ ≤ 1 - ϰ/4`, `ϰ ≤ 4(1 - ρ)` and
`|c - ρ| = 1 - ρ`. -/
theorem sec4_rho_facts (c : ℂ) (hc : ‖c‖ ≤ 1) (hc1 : c ≠ 1) :
    0 < edef c ∧ 0 ≤ etadef c / edef c ∧ etadef c / edef c ≤ 1 - edef c / 4 ∧
      edef c ≤ 4 * (1 - etadef c / edef c) ∧ ‖c - ((etadef c / edef c : ℝ) : ℂ)‖ = 1 - etadef c / edef c :=
  Proofs.sec4_rho_facts_proved c hc hc1

/-- Section 4: for `|c| ≤ 1` the comparison function `u/(1 - cu)²` belongs to `𝒮`, equals `k(cu)/c` for `c ≠ 0`, has the
second coefficient `2c`, and is the Koebe function when `c = 1`. -/
theorem sec4_model_mem_S (c : ℂ) (hc : ‖c‖ ≤ 1) :
    InS (fun u => u / (1 - c * u) ^ 2) ∧ (c ≠ 0 → ∀ u : ℂ, u / (1 - c * u) ^ 2 = koebe (c * u) / c) ∧
      coeff (fun u => u / (1 - c * u) ^ 2) 2 = 2 * c ∧ (c = 1 → (fun u => u / (1 - c * u) ^ 2) = koebe) :=
  Proofs.sec4_model_mem_S_proved c hc

/-- Section 4: `ν(ν + 2τ₁) = (c² - τ²)/Ψ²`. For `9/20 ≤ τ ≤ ½` and `|c| ≤ 1`: `|ν| ≤ 1/(1 - τ) ≤ 2`,
`|ν(ν + 2τ₁)| ≤ (1 + τ²)/Ψ² ≤ 20/9` and `y² = ¼ - τ² ≤ 19/400`. On a disc `|c| < R` with `R > 1` the denominators of
`Q̂` and `T̂` have no zero, and `Q̂`, `T̂` and `Π̂_o(iy)` are holomorphic functions of `c`. -/
theorem sec4_hat_bounds (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) :
    (∀ c : ℂ, nuτ τ c * (nuτ τ c + 2 * (βτ τ : ℂ)) = (c ^ 2 - (τ : ℂ) ^ 2) / (vτ τ : ℂ) ^ 2) ∧
      (∀ c : ℂ, ‖c‖ ≤ 1 →
        ‖nuτ τ c‖ ≤ 1 / (1 - τ) ∧ ‖nuτ τ c * (nuτ τ c + 2 * (βτ τ : ℂ))‖ ≤ (1 + τ ^ 2) / vτ τ ^ 2) ∧
      1 / (1 - τ) ≤ 2 ∧ (1 + τ ^ 2) / vτ τ ^ 2 ≤ 20 / 9 ∧ ysq τ ≤ 19 / 400 ∧
      ∃ R : ℝ, 1 < R ∧ DifferentiableOn ℂ (Qhat τ) (ball (0 : ℂ) R) ∧
        DifferentiableOn ℂ (That τ) (ball (0 : ℂ) R) ∧ DifferentiableOn ℂ (PihatO τ) (ball (0 : ℂ) R) ∧
        ∀ c ∈ ball (0 : ℂ) R,
          (1 + nuτ τ c ^ 2 * (ysq τ : ℂ)) * (1 - nuτ τ c * (nuτ τ c + 2 * (βτ τ : ℂ)) * (ysq τ : ℂ)) ≠ 0 ∧
          1 - 2 * (βτ τ : ℂ) * nuτ τ c * (ysq τ : ℂ) -
            (nuτ τ c ^ 4 + 2 * (βτ τ : ℂ) * nuτ τ c ^ 3) * (ysq τ : ℂ) ^ 2 ≠ 0 := Proofs.sec4_hat_bounds_proved τ h1 h2

/-- Section 4: for `9/20 ≤ τ < ½`, `Q̂(τ, 1) = Q_k(τ) = y²/((½ + τ) · ¾ · (5/4 + 2τ)) ≥ (16/27) y²`, and this is the
quotient of the Koebe function at the pair `-τ ± iy`. -/
theorem eq_Qk (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) :
    Qhat τ 1 = (Qk τ : ℂ) ∧ Qk τ = ysq τ / ((1 / 2 + τ) * (3 / 4) * (5 / 4 + 2 * τ)) ∧ 16 / 27 * ysq τ ≤ Qk τ ∧
      Q koebe (-(τ : ℂ) + (yτ τ : ℂ) * I) (-(τ : ℂ) - (yτ τ : ℂ) * I) = (Qk τ : ℂ) := Proofs.eq_Qk_proved τ h1 h2

/-- Lemma 4.3: let `9/20 ≤ τ < ½`, `|c| ≤ 1`, `c ≠ 1`, `ϰ = 2(1 - Re c)`, `η = 1 - |c|²` and `ρ = η/ϰ`. Then
`Re Q̂(τ, c) ≥ Q_k(τ) + ϰ m(ρ) ≥ (16/27) y² + ϰ m(ρ)` with `m(ρ) = 22/25 + (21/100)ρ`. -/
theorem lem_4_3 (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) (c : ℂ) (hc : ‖c‖ ≤ 1) (hc1 : c ≠ 1) :
    Qk τ + edef c * mρ (etadef c / edef c) ≤ (Qhat τ c).re ∧
      16 / 27 * ysq τ + edef c * mρ (etadef c / edef c) ≤ Qk τ + edef c * mρ (etadef c / edef c) :=
  Proofs.lem_4_3_proved τ h1 h2 c hc hc1

/-- The first step of the proof of Lemma 4.3: for `9/20 ≤ τ < ½`, `|c| = 1`, `c₁ = Re c` and `ϰ = 2(1 - c₁)`,
`Re Q̂ ≥ Q_k + (13/10)ϰ - (21/200)ϰ² = Q_k + (1 - c₁)(109/50 + (21/50)c₁)`. -/
theorem sec4_circle (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) (c : ℂ) (hc : ‖c‖ = 1) :
    Qk τ + 13 / 10 * edef c - 21 / 200 * edef c ^ 2 ≤ (Qhat τ c).re ∧
      13 / 10 * edef c - 21 / 200 * edef c ^ 2 = (1 - c.re) * (109 / 50 + 21 / 50 * c.re) :=
  Proofs.sec4_circle_proved τ h1 h2 c hc

/-- Lemma 4.4(iv): for `9/20 ≤ τ ≤ ½` with `0 < y ≤ y₀`, `|c| ≤ 1` and `|ν| ≤ ν⁺ ≤ 2`, we have `|T̂| ≤ T⁺` and
`|Π̂_o(iy)| ≥ Π̂₋`. -/
theorem lem_4_4_iv (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (hy : 0 < yτ τ) (hy0 : yτ τ ≤ y0) (c : ℂ)
    (hc : ‖c‖ ≤ 1) (νp : ℝ) (hν : ‖nuτ τ c‖ ≤ νp) (hνp : νp ≤ 2) :
    ‖That τ c‖ ≤ TPlusOf νp ∧ PihatLowOf νp ≤ ‖PihatO τ c‖ := Proofs.lem_4_4_iv_proved τ h1 h2 hy hy0 c hc νp hν hνp

/-- The proof of Lemma 4.4(iv), the numerator of `T̂`: `|-4τν³ + (6 + 2τ²/Ψ)ν² + (4τ/Ψ²)ν - Q_0(ν⁴ + 2τ₁ν³)y²|` is at
most `2(ν⁺)³ + (20/3)(ν⁺)² + (32/9)ν⁺ + (16/3)((ν⁺)⁴ + (4/3)(ν⁺)³)y₀²`. Lean writes `vτ`, `βτ`, `Dτ`, `ysq` for `Ψ`,
`τ₁`, `Q_0`, `y²`. -/
theorem sec4_That_num (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (hy0 : yτ τ ≤ y0) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (νp : ℝ) (hν : ‖nuτ τ c‖ ≤ νp) :
    ‖-4 * τ * nuτ τ c ^ 3 + (6 + 2 * τ ^ 2 / (vτ τ : ℂ)) * nuτ τ c ^ 2 + 4 * τ / (vτ τ : ℂ) ^ 2 * nuτ τ c -
        Dτ τ c * (nuτ τ c ^ 4 + 2 * (βτ τ : ℂ) * nuτ τ c ^ 3) * (ysq τ : ℂ)‖ ≤
      2 * νp ^ 3 + 20 / 3 * νp ^ 2 + 32 / 9 * νp + 16 / 3 * (νp ^ 4 + 4 / 3 * νp ^ 3) * y0 ^ 2 :=
  Proofs.sec4_That_num_proved τ h1 h2 hy0 c hc νp hν

/-- The proof of Lemma 4.4(iv), the denominator of `T̂`: `|1 - 2τ₁νy² - (ν⁴ + 2τ₁ν³)y⁴|` is at least
`1 - (4/3)ν⁺y₀² - ((ν⁺)⁴ + (4/3)(ν⁺)³)y₀⁴`. Since `ν⁺ ≤ 2`, this is at least `1 - (8/3)y₀² - (80/3)y₀⁴ > 4/5`. -/
theorem sec4_That_den (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (hy0 : yτ τ ≤ y0) (c : ℂ)
    (νp : ℝ) (hν : ‖nuτ τ c‖ ≤ νp) (hνp : νp ≤ 2) :
    1 - 4 / 3 * νp * y0 ^ 2 - (νp ^ 4 + 4 / 3 * νp ^ 3) * y0 ^ 4 ≤
        ‖1 - 2 * (βτ τ : ℂ) * nuτ τ c * (ysq τ : ℂ) - (nuτ τ c ^ 4 + 2 * (βτ τ : ℂ) * nuτ τ c ^ 3) * (ysq τ : ℂ) ^ 2‖ ∧
      1 - 8 / 3 * y0 ^ 2 - 80 / 3 * y0 ^ 4 ≤ 1 - 4 / 3 * νp * y0 ^ 2 - (νp ^ 4 + 4 / 3 * νp ^ 3) * y0 ^ 4 ∧
      (4 / 5 : ℝ) < 1 - 8 / 3 * y0 ^ 2 - 80 / 3 * y0 ^ 4 := Proofs.sec4_That_den_proved τ h1 h2 hy0 c νp hν hνp

/-- The proof of Lemma 4.4(iv), the bounds for the single factors: `τ²/Ψ ≤ 1/3`, `τ/Ψ² ≤ 8/9`, `|Q_0| ≤ 16/3` and
`|2τ₁ν| ≤ (4/3)ν⁺`. -/
theorem sec4_hat_elem_bounds (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (νp : ℝ) (hν : ‖nuτ τ c‖ ≤ νp) :
    τ ^ 2 / vτ τ ≤ 1 / 3 ∧ τ / vτ τ ^ 2 ≤ 8 / 9 ∧ ‖Dτ τ c‖ ≤ 16 / 3 ∧
      ‖2 * (βτ τ : ℂ) * nuτ τ c‖ ≤ 4 / 3 * νp := Proofs.sec4_hat_elem_bounds_proved τ h1 h2 c hc νp hν

/-- The proof of Lemma 4.4(iv): `T⁺` and `Π̂₋` are the quotients of the bounds for the numerators and the
denominators. -/
theorem sec4_hat_quotients (νp : ℝ) :
    TPlusOf νp = (2 * νp ^ 3 + 20 / 3 * νp ^ 2 + 32 / 9 * νp + 16 / 3 * (νp ^ 4 + 4 / 3 * νp ^ 3) * y0 ^ 2) /
        (1 - 4 / 3 * νp * y0 ^ 2 - (νp ^ 4 + 4 / 3 * νp ^ 3) * y0 ^ 4) ∧
      PihatLowOf νp = (1 - min (20 / 9) (νp ^ 2 + 4 / 3 * νp) * y0 ^ 2) / (1 + νp ^ 2 * y0 ^ 2) ^ 2 :=
  Proofs.sec4_hat_quotients_proved νp

/-- The proof of Lemma 4.4(iv), the numerator of `Π̂_o(iy)`: `|ν(ν + 2τ₁)| ≤ min(20/9, (ν⁺)² + (4/3)ν⁺)`, and therefore
`|1 - ν(ν + 2τ₁)y²| ≥ 1 - min(20/9, (ν⁺)² + (4/3)ν⁺)y₀²`. -/
theorem sec4_PihatO_num (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (hy0 : yτ τ ≤ y0) (c : ℂ)
    (hc : ‖c‖ ≤ 1) (νp : ℝ) (hν : ‖nuτ τ c‖ ≤ νp) :
    ‖nuτ τ c * (nuτ τ c + 2 * (βτ τ : ℂ))‖ ≤ min (20 / 9) (νp ^ 2 + 4 / 3 * νp) ∧
      1 - min (20 / 9) (νp ^ 2 + 4 / 3 * νp) * y0 ^ 2 ≤
        ‖1 - nuτ τ c * (nuτ τ c + 2 * (βτ τ : ℂ)) * (ysq τ : ℂ)‖ := Proofs.sec4_PihatO_num_proved τ h1 h2 hy0 c hc νp hν

/-- The proof of Lemma 4.4(iv), the denominator of `Π̂_o(iy)`: `|1 + ν²y²|² ≤ (1 + (ν⁺)²y₀²)²`. -/
theorem sec4_PihatO_den (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (hy0 : yτ τ ≤ y0) (c : ℂ)
    (νp : ℝ) (hν : ‖nuτ τ c‖ ≤ νp) :
    ‖1 + nuτ τ c ^ 2 * (ysq τ : ℂ)‖ ^ 2 ≤ (1 + νp ^ 2 * y0 ^ 2) ^ 2 := Proofs.sec4_PihatO_den_proved τ h1 h2 hy0 c νp hν

/-- Lemma 4.5(i): for `9/20 ≤ τ < ½` and `|c| ≤ 1`, with the functions `T_j` of the lemma at `ξ = iy`,
`∑_{j=2}^{5} |T_j|²/(2j - 1) ≤ 20 + 130ϰ`. -/
theorem lem_4_5_i (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    ∑ j ∈ Finset.Icc 2 5, ‖TJ τ c j‖ ^ 2 / (2 * (j : ℝ) - 1) ≤ 20 + 130 * edef c := Proofs.lem_4_5_i_proved τ h1 h2 c hc

/-- The proofs of Lemmas 4.3 and 4.5: `Ψ⁴` times the denominator `(1 + ν²y²)(1 - ν(ν + 2τ₁)y²)` of `Q̂` is the
polynomial `𝒥(c) = (Ψ² + (c - τ)²y²)(Ψ² - (c² - τ²)y²)`, for every `c`. Moreover `4 - 7τ² = 4Ψ²(1 + τ₁²y²)` and
`4 - 7τ² ≥ 9/4`. -/
theorem sec4_Qcal (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (c : ℂ) :
    (vτ τ : ℂ) ^ 4 * ((1 + nuτ τ c ^ 2 * (ysq τ : ℂ)) *
        (1 - nuτ τ c * (nuτ τ c + 2 * (βτ τ : ℂ)) * (ysq τ : ℂ))) =
      ((vτ τ : ℂ) ^ 2 + (c - τ) ^ 2 * (ysq τ : ℂ)) * ((vτ τ : ℂ) ^ 2 - (c ^ 2 - (τ : ℂ) ^ 2) * (ysq τ : ℂ)) ∧
    4 - 7 * τ ^ 2 = 4 * vτ τ ^ 2 * (1 + βτ τ ^ 2 * ysq τ) ∧ (9 / 4 : ℝ) ≤ 4 - 7 * τ ^ 2 :=
  Proofs.sec4_Qcal_proved τ h1 h2 c

/-- The proof of Lemma 4.5: for every `j` the function `T_j` is holomorphic in `c` near the closed disc `|c| ≤ 1`,
namely on a disc of radius `R > 1` that does not depend on `j`. -/
theorem sec4_TJ_holo (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) :
    ∃ R : ℝ, 1 < R ∧ ∀ j : ℕ, DifferentiableOn ℂ (fun c => TJ τ c j) (ball (0 : ℂ) R) :=
  Proofs.sec4_TJ_holo_proved τ h1 h2

/-- Lemma 4.7: let `9/20 ≤ τ ≤ ½`, `|c| ≤ 1`, `ϰ > 0` and `ρ ≥ ρ₋`. Then `|ν| ≤ max(20/29, 2 - (8/3)ρ₋)` and
`η ≤ 4ρ(1 - ρ)`. -/
theorem lem_4_7 (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (c : ℂ) (hc : ‖c‖ ≤ 1) (he : 0 < edef c) (ρm : ℝ)
    (hρ : ρm ≤ etadef c / edef c) :
    ‖nuτ τ c‖ ≤ max (20 / 29) (2 - 8 / 3 * ρm) ∧
      etadef c ≤ 4 * (etadef c / edef c) * (1 - etadef c / edef c) := Proofs.lem_4_7_proved τ h1 h2 c hc he ρm hρ

/-- Section 4: the numbers of Lemma 4.8 are valid bounds on their cell. For `9/20 ≤ τ ≤ ½`, `|c| ≤ 1`, `c ≠ 1` and
`ρ = η/ϰ ∈ [i/256, (i+1)/256]` we have `|ν| ≤ ν⁺ ≤ 2`, `η ≤ η⁺ ≤ 1`, `ϰ ≤ ϰ⁺` and `(20 + N₆² + 130ϰ)^{1/2} ≤ n⁺`. -/
theorem sec4_caps_valid (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (c : ℂ) (hc : ‖c‖ ≤ 1) (hc1 : c ≠ 1) (i : ℕ)
    (hi : i ≤ 255) (hlo : (i : ℝ) / 256 ≤ etadef c / edef c) (hhi : etadef c / edef c ≤ ((i : ℝ) + 1) / 256) :
    ‖nuτ τ c‖ ≤ nuPlus ((i : ℝ) / 256) ∧ nuPlus ((i : ℝ) / 256) ≤ 2 ∧
      etadef c ≤ etaPlus ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) ∧
      etaPlus ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) ≤ 1 ∧ edef c ≤ ePlus ((i : ℝ) / 256) ∧
      Real.sqrt (Mcap ((i : ℝ) / 256) + 130 * edef c) ≤ nPlus ((i : ℝ) / 256) :=
  Proofs.sec4_caps_valid_proved τ h1 h2 c hc hc1 i hi hlo hhi

/-- Section 4: for the rotation `k_π` of the Koebe function the quotient has the exact order `sin²(θ/2)` for small `θ`.
So the bound of Proposition 4.1 cannot hold with a fixed positive constant in place of `sin²(θ/2)/80`. -/
theorem sec4_no_constant :
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      C₁ * Real.sin (θ / 2) ^ 2 ≤ (Q (rotate Real.pi koebe) (zθ θ) (conj (zθ θ))).re ∧
        (Q (rotate Real.pi koebe) (zθ θ) (conj (zθ θ))).re ≤ C₂ * Real.sin (θ / 2) ^ 2) ∧
      ∀ κ : ℝ, 0 < κ → ∃ f : ℂ → ℂ, InS f ∧ ∃ θ : ℝ, 0 < θ ∧ θ ≤ θ₀ ∧ (Q f (zθ θ) (conj (zθ θ))).re < κ :=
  Proofs.sec4_no_constant_proved

/-! ## Section 4: the statements with power series

A function `φ` with `IsSqrtQuot (fT f τ) φ` carries the coefficients `b_{2j-1} = coeff φ j`. -/

/-- Section 4: `f_{-τ}(u)/u` has no zero in `𝔻`, so there is exactly one `φ` with `φ(0) = 1` and `φ(u)² = u/f_{-τ}(u)`.
The function `G_τ(ζ) = (f_{-τ}(ζ⁻²))^{-1/2} = ζ φ(ζ⁻²)` is holomorphic, odd and injective in `|ζ| > 1`, and
`G_τ(ζ) = ζ - cζ⁻¹ + ∑_{j ≥ 2} b_{2j-1} ζ^{1-2j}`. -/
theorem sec4_Gtau (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) :
    ∃ φ : ℂ → ℂ, IsSqrtQuot (fT f τ) φ ∧
      (∀ ψ : ℂ → ℂ, IsSqrtQuot (fT f τ) ψ → Set.EqOn ψ φ (ball (0 : ℂ) 1)) ∧
      coeff φ 1 = -cOf f τ ∧
      (∀ ζ : ℂ, 1 < ‖ζ‖ → Gtau φ ζ ^ 2 * fT f τ ((ζ ^ 2)⁻¹) = 1) ∧
      DifferentiableOn ℂ (Gtau φ) {ζ : ℂ | 1 < ‖ζ‖} ∧
      (∀ ζ : ℂ, 1 < ‖ζ‖ → Gtau φ (-ζ) = -Gtau φ ζ) ∧
      Set.InjOn (Gtau φ) {ζ : ℂ | 1 < ‖ζ‖} ∧
      ∀ ζ : ℂ, 1 < ‖ζ‖ → HasSum (fun n : ℕ => Glaurent (cOf f τ) φ n * (ζ ^ n)⁻¹) (Gtau φ ζ - ζ) :=
  Proofs.sec4_Gtau_proved f hf τ h1 h2

/-- Section 4: the area theorem for `G_τ` reads `|c|² + ∑_{j ≥ 2} (2j - 1)|b_{2j-1}|² ≤ 1`, that is,
`∑_{j ≥ 2} (2j - 1)|b_{2j-1}|² ≤ η`. The area theorem is a hypothesis. -/
theorem sec4_area (hArea : AreaTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2)
    (φ : ℂ → ℂ) (hφ : IsSqrtQuot (fT f τ) φ) :
    Summable (fun j : ℕ => if 2 ≤ j then (2 * (j : ℝ) - 1) * ‖coeff φ j‖ ^ 2 else 0) ∧
      ‖cOf f τ‖ ^ 2 + ∑' j : ℕ, (if 2 ≤ j then (2 * (j : ℝ) - 1) * ‖coeff φ j‖ ^ 2 else 0) ≤ 1 ∧
      ∑' j : ℕ, (if 2 ≤ j then (2 * (j : ℝ) - 1) * ‖coeff φ j‖ ^ 2 else 0) ≤ etadef (cOf f τ) :=
  Proofs.sec4_area_proved hArea f hf τ h1 h2 φ hφ

/-- Section 4: `ϰ = 0` forces `c = 1`, `η = 0` and `b_{2j-1} = 0` for all `j`, that is, `f_{-τ} = k` on `𝔻`. The area
theorem is a hypothesis. -/
theorem sec4_e_zero (hArea : AreaTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2)
    (φ : ℂ → ℂ) (hφ : IsSqrtQuot (fT f τ) φ) (he : edef (cOf f τ) = 0) :
    cOf f τ = 1 ∧ etadef (cOf f τ) = 0 ∧ (∀ j : ℕ, 2 ≤ j → coeff φ j = 0) ∧
      Set.EqOn (fT f τ) koebe (ball (0 : ℂ) 1) := Proofs.sec4_e_zero_proved hArea f hf τ h1 h2 φ hφ he

/-- Section 4: the automorphism `u ↦ (u - τ)/(1 - τu)` sends `u = ξ/(Ψ + τξ)` to `-τ + ξ`, so
`Π(ξ) = Ψ f_{-τ}(ξ/(Ψ + τξ))` and `Π = N/(1 - νξ + B)²` with `N = ξ(1 + τ₁ξ)`. Moreover `π₁ = 1` and `π₂ = (2c - τ)/Ψ`.
The paper says "for small `ξ`", and here `|ξ| < 1/4`. The formula is written as `Π (1 - νξ + B)² = N`. -/
theorem sec4_Pi_formula (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2)
    (φ : ℂ → ℂ) (hφ : IsSqrtQuot (fT f τ) φ) :
    (∀ ξ ∈ ball (0 : ℂ) (1 / 4),
      (ξ / ((vτ τ : ℂ) + (τ : ℂ) * ξ) - (τ : ℂ)) / (1 - (τ : ℂ) * (ξ / ((vτ τ : ℂ) + (τ : ℂ) * ξ))) = -(τ : ℂ) + ξ) ∧
      (∀ ξ ∈ ball (0 : ℂ) (1 / 4), PiF f τ ξ = (vτ τ : ℂ) * fT f τ (ξ / ((vτ τ : ℂ) + (τ : ℂ) * ξ))) ∧
      (∀ ξ ∈ ball (0 : ℂ) (1 / 4), PiF f τ ξ * Lfun τ (cOf f τ) φ ξ ^ 2 = Nfun τ ξ) ∧
      coeff (PiF f τ) 1 = 1 ∧ coeff (PiF f τ) 2 = (2 * cOf f τ - (τ : ℂ)) / (vτ τ : ℂ) :=
  Proofs.sec4_Pi_formula_proved f hf τ h1 h2 φ hφ

/-- Lemma 4.2: `Π_o(ξ) = (Π(ξ) - Π(-ξ))/(2ξ)` and `Q_f(-τ + ξ, -τ - ξ) = Q_0 + ξ² Υ(ξ)/Π_o(ξ)` with
`Q_0 = 2(1 - 2τc)/Ψ`, for `0 < |ξ| < 1/4`. At `ξ = iy` this is `Q_f(-τ + iy, -τ - iy) = Q_0 - y²T`. -/
theorem lem_4_2 (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) :
    (∀ ξ : ℂ, ξ ≠ 0 → ξ ∈ ball (0 : ℂ) (1 / 4) →
      PiOddSer (coeff (PiF f τ)) ξ = (PiF f τ ξ - PiF f τ (-ξ)) / (2 * ξ) ∧
        Q f (-(τ : ℂ) + ξ) (-(τ : ℂ) - ξ) =
          Dτ τ (cOf f τ) + ξ ^ 2 * UpsSer τ (coeff (PiF f τ)) ξ / PiOddSer (coeff (PiF f τ)) ξ) ∧
      Q f (-(τ : ℂ) + xiτ τ) (-(τ : ℂ) - xiτ τ) = Dτ τ (cOf f τ) - (ysq τ : ℂ) * Tser τ (coeff (PiF f τ)) :=
  Proofs.lem_4_2_proved f hf τ h1 h2

/-- Section 4: the number `Q_0 = 2 + zf''(z)/f'(z)` at `z = -τ` is the diagonal value of `Q_f`, that is the limit of
`Q_f(-τ, w)` as `w → -τ`. Moreover `Q_0 = 2 - 2τπ₂`. -/
theorem sec4_D_diagonal (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) :
    Dτ τ (cOf f τ) = 2 + -(τ : ℂ) * deriv (deriv f) (-(τ : ℂ)) / deriv f (-(τ : ℂ)) ∧
      Dτ τ (cOf f τ) = 2 - 2 * (τ : ℂ) * coeff (PiF f τ) 2 ∧
      Tendsto (fun w => Q f (-(τ : ℂ)) w) (𝓝[≠] (-(τ : ℂ))) (𝓝 (Dτ τ (cOf f τ))) :=
  Proofs.sec4_D_diagonal_proved f hf τ h1 h2

/-- Section 4: for the comparison function, where all `b_{2j-1}` are `0` and `Π̂ = N/(1 - νξ)²`, the first two
coefficients are `1` and `(2c - τ)/Ψ`, and `Π̂_o(iy)`, `T̂` and `Q̂ = Q_0 - y²T̂` have the closed forms of the paper. -/
theorem sec4_hat_closed (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    coeff (Pihat τ c) 1 = 1 ∧ coeff (Pihat τ c) 2 = (2 * c - (τ : ℂ)) / (vτ τ : ℂ) ∧
      PiOddSer (coeff (Pihat τ c)) (xiτ τ) = PihatO τ c ∧
      Tser τ (coeff (Pihat τ c)) = That τ c ∧
      Dτ τ c - (ysq τ : ℂ) * That τ c = Qhat τ c := Proofs.sec4_hat_closed_proved τ h1 h2 c hc

/-- Section 4: `Q_f(-τ + iy, -τ - iy) - Q̂ = -y²(T - T̂)`. The area theorem is a hypothesis. -/
theorem sec4_diff (hArea : AreaTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) :
    Q f (-(τ : ℂ) + xiτ τ) (-(τ : ℂ) - xiτ τ) - Qhat τ (cOf f τ) =
      -(ysq τ : ℂ) * (Tser τ (coeff (PiF f τ)) - That τ (cOf f τ)) := Proofs.sec4_diff_proved hArea f hf τ h1 h2

/-- Section 4: `Re Q_f(-τ + iy, -τ - iy) ≥ Re Q̂ - y²|Ṫ| - y²|T - T̂ - Ṫ|`. The area theorem is a hypothesis. -/
theorem sec4_majorant_split (hArea : AreaTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ)
    (h2 : τ < 1 / 2) (φ : ℂ → ℂ) (hφ : IsSqrtQuot (fT f τ) φ) :
    (Qhat τ (cOf f τ)).re - ysq τ * ‖Tdot τ (cOf f τ) φ‖ -
        ysq τ * ‖Tser τ (coeff (PiF f τ)) - That τ (cOf f τ) - Tdot τ (cOf f τ) φ‖ ≤
      (Q f (-(τ : ℂ) + xiτ τ) (-(τ : ℂ) - xiτ τ)).re := Proofs.sec4_majorant_split_proved hArea f hf τ h1 h2 φ hφ

/-- Section 4, the rules for majorants: if `F ≪ Z`, then `|F(ξ)| ≤ Z(|ξ|)` wherever `Z` converges. Sums and products
preserve the relation. If `F(0) = Z(0) = 0`, then `(1 - F)⁻¹ ≪ (1 - Z)⁻¹`, where the inverses `g` and `G` are given by
`g = 1 + F g` and `G = 1 + Z G`. -/
theorem sec4_majorant_rules :
    (∀ (F : ℕ → ℂ) (Z : ℕ → ℝ) (ξ : ℂ), Majorizes F Z → Summable (fun n => Z n * ‖ξ‖ ^ n) →
      Summable (fun n => F n * ξ ^ n) ∧ ‖∑' n, F n * ξ ^ n‖ ≤ ∑' n, Z n * ‖ξ‖ ^ n) ∧
    (∀ (F G : ℕ → ℂ) (Z W : ℕ → ℝ), Majorizes F Z → Majorizes G W →
      Majorizes (fun n => F n + G n) (fun n => Z n + W n) ∧ Majorizes (cmul F G) (cmul Z W)) ∧
    (∀ (F g : ℕ → ℂ) (Z G : ℕ → ℝ), Majorizes F Z → F 0 = 0 → Z 0 = 0 →
      (∀ n, g n = (if n = 0 then 1 else 0) + cmul F g n) →
      (∀ n, G n = (if n = 0 then 1 else 0) + cmul Z G n) → Majorizes g G) := Proofs.sec4_majorant_rules_proved

/-- Section 4: for a majorant `Z` whose coefficients of `x` and `x²` are `0`, `𝔥[Z] = ∑_{j ≥ 1} Z_{2j+1} x^{2j}` and
`𝔴[Z] = ∑_{j ≥ 1} [(2j + 10/3)Z_{2j+1} + (j+1)Z_{2j+2}] x^{2j-2}`. Both increase with `x ≥ 0` inside the disc of
convergence. -/
theorem sec4_hw_coeff (Z : ℕ → ℝ) (hZ : ∀ n, 0 ≤ Z n) (hZ1 : Z 1 = 0) (hZ2 : Z 2 = 0) (Zf : ℝ → ℝ) (r : ℝ)
    (hr : 0 < r) (hsum : ∀ x : ℝ, |x| < r → HasSum (fun n => Z n * x ^ n) (Zf x)) :
    (∀ x : ℝ, 0 < x → x < r → frakHat Zf x = hCoef Z x ∧ frakWat Zf x = wCoef Z x) ∧
      MonotoneOn (hCoef Z) (Set.Ico 0 r) ∧ MonotoneOn (wCoef Z) (Set.Ico 0 r) :=
  Proofs.sec4_hw_coeff_proved Z hZ hZ1 hZ2 Zf r hr hsum

/-- Section 4: the weights `2j + 10/3` and `j + 1` bound the factors `2j + 2τπ₂` and `2τ(j + 1)` in the coefficients of
`Υ`, because `2τ ≤ 1` and `|π₂| ≤ 10/3` for `π₂ = (2c - τ)/Ψ`. -/
theorem sec4_weight_bounds (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    ‖(2 * c - (τ : ℂ)) / (vτ τ : ℂ)‖ ≤ 10 / 3 ∧
      ∀ j : ℕ, ‖2 * (j : ℂ) + 2 * (τ : ℂ) * ((2 * c - (τ : ℂ)) / (vτ τ : ℂ))‖ ≤ 2 * j + 10 / 3 ∧
        ‖2 * (τ : ℂ) * ((j : ℂ) + 1)‖ ≤ (j : ℝ) + 1 :=
  Proofs.sec4_weight_bounds_proved τ h1 h2 c hc

/-- Lemma 4.4(i): let `ΔΠ = ∑_{n ≥ 3} Δπ_n ξⁿ ≪ Z`, and let `ΔΠ_o` and `ΔΥ` be formed from the `Δπ_n` by the linear
rules of Lemma 4.2 with a fixed `π₂ = (2c - τ)/Ψ`. Then `|ΔΠ_o(iy)| ≤ 𝔥[Z](y)` and `|ΔΥ(iy)| ≤ 𝔴[Z](y)`. The last
hypothesis says that the series `∑ (n+1) Z_n yⁿ` converges. -/
theorem lem_4_4_i (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2) (y : ℝ) (hy : 0 < y) (hy0 : y ≤ y0) (c : ℂ)
    (hc : ‖c‖ ≤ 1) (dp : ℕ → ℂ) (Z : ℕ → ℝ) (hdp : ∀ n, n ≤ 2 → dp n = 0) (hmaj : Majorizes dp Z)
    (hZs : Summable (fun n : ℕ => ((n : ℝ) + 1) * Z n * y ^ n)) :
    ‖PiOddSer dp (I * (y : ℂ))‖ ≤ hCoef Z y ∧
      ‖UpsLin τ ((2 * c - (τ : ℂ)) / (vτ τ : ℂ)) dp (I * (y : ℂ))‖ ≤ wCoef Z y :=
  Proofs.lem_4_4_i_proved τ h1 h2 y hy hy0 c hc dp Z hdp hmaj hZs

/-- Lemma 4.4(ii): for every `f ∈ 𝒮`, `|Π_o(iy) - 1| ≤ ς(y)`. De Branges' theorem is a hypothesis. The
other theorems do not use this lemma. -/
theorem lem_4_4_ii (hDB : DeBrangesTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2)
    (y : ℝ) (hy : 0 < y) (hy0 : y ≤ y0) :
    ‖PiOddSer (coeff (PiF f τ)) (I * (y : ℂ)) - 1‖ ≤ epsOf y := Proofs.lem_4_4_ii_proved hDB f hf τ h1 h2 y hy hy0

/-- Lemma 4.4(iii): `B ≪ √η B₁` and `B² ≪ η B₂`, as series in `ξ`. The area theorem is a hypothesis. -/
theorem lem_4_4_iii (hArea : AreaTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ ≤ 1 / 2)
    (φ : ℂ → ℂ) (hφ : IsSqrtQuot (fT f τ) φ) :
    Majorizes (coeff (Bser τ φ)) (fun n => Real.sqrt (etadef (cOf f τ)) * (coeff B1c n).re) ∧
      Majorizes (coeff (fun ξ => Bser τ φ ξ ^ 2)) (fun n => etadef (cOf f τ) * (coeff B2c n).re) :=
  Proofs.lem_4_4_iii_proved hArea f hf τ h1 h2 φ hφ

/-- Section 4, the first variation: `N/(1 - νξ + λB)²` is `Π` at `λ = 1` and the comparison function `Π̂` at `λ = 0`.
Its derivative at `λ = 0` is `Π̇ = -2NB/(1 - νξ)³ = ∑_{j ≥ 2} b_{2j-1} Π_j`, and the derivative of the number `T` at
`λ = 0` is `Ṫ = ∑_{j ≥ 2} b_{2j-1} T_j`. Here `λ` is complex, and in the paper it is real with `0 ≤ λ ≤ 1`. The area
theorem is a hypothesis. -/
theorem sec4_first_variation (hArea : AreaTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ)
    (h2 : τ < 1 / 2) (φ : ℂ → ℂ) (hφ : IsSqrtQuot (fT f τ) φ) :
    (∀ ξ ∈ ball (0 : ℂ) (1 / 4), PiLam τ (cOf f τ) φ 1 ξ = PiF f τ ξ ∧ PiLam τ (cOf f τ) φ 0 ξ = Pihat τ (cOf f τ) ξ ∧
      HasDerivAt (fun lam : ℂ => PiLam τ (cOf f τ) φ lam ξ)
        (-2 * Nfun τ ξ * Bser τ φ ξ / (1 - nuτ τ (cOf f τ) * ξ) ^ 3) 0 ∧
      -2 * Nfun τ ξ * Bser τ φ ξ / (1 - nuτ τ (cOf f τ) * ξ) ^ 3 =
        ∑' j : ℕ, if 2 ≤ j then coeff φ j * PiJ τ (cOf f τ) j ξ else 0) ∧
      HasDerivAt (fun lam : ℂ => Tser τ (coeff (PiLam τ (cOf f τ) φ lam))) (Tdot τ (cOf f τ) φ) 0 :=
  Proofs.sec4_first_variation_proved hArea f hf τ h1 h2 φ hφ

/-- Section 4: `T_j = (Υ_j - T̂ Π_{j,o})/Π̂_o`, where `Υ_j` and `Π_{j,o}` are formed from `Π_j` by the linear rules of
Lemma 4.2 with a fixed `π₂`. The number `TJ` on the right side is the closed form of Lemma 4.5. -/
theorem sec4_Tj_closed (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) (c : ℂ) (hc : ‖c‖ ≤ 1) (j : ℕ) (hj : 2 ≤ j) :
    (UpsLin τ ((2 * c - (τ : ℂ)) / (vτ τ : ℂ)) (coeff (PiJ τ c j)) (xiτ τ) -
        That τ c * PiOddSer (coeff (PiJ τ c j)) (xiτ τ)) / PihatO τ c = TJ τ c j :=
  Proofs.sec4_Tj_closed_proved τ h1 h2 c hc j hj

/-- Lemma 4.4(i), its last sentence: `Π` and `Π̂` with the same `τ` and `c` have the same coefficients up to `ξ²`, so
their difference starts at `ξ³`. The same holds for the derivatives `Π_j` with respect to `b_{2j-1}`. -/
theorem sec4_low_coeffs (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) :
    (∀ n : ℕ, n ≤ 2 → coeff (PiF f τ) n = coeff (Pihat τ (cOf f τ)) n) ∧
      ∀ c : ℂ, ∀ j : ℕ, 2 ≤ j → ∀ n : ℕ, n ≤ 2 → coeff (PiJ τ c j) n = 0 := Proofs.sec4_low_coeffs_proved f hf τ h1 h2

/-- Section 4: the denominators of the majorants, namely `1 - ⅔x`, `1 - 2x`, `1 - ν⁺x` with `ν⁺ ≤ 2` and
`𝒴 = 1 - ν⁺x - √η⁺ B₁` with `η⁺ ≤ 1`, are positive for `|x| ≤ 1/4`. Moreover `𝒴(1/4) ≥ 1/2 - 2/15`, and the coefficients
of `B₁` are not negative. -/
theorem sec4_majorant_conv (νp ηp : ℝ) (hν0 : 0 ≤ νp) (hν : νp ≤ 2) (hη0 : 0 ≤ ηp) (hη : ηp ≤ 1) :
    1 / 2 - 2 / 15 ≤ fdOf νp ηp (1 / 4) ∧ (∀ n : ℕ, (coeff B1c n).im = 0 ∧ 0 ≤ (coeff B1c n).re) ∧
      ∀ x : ℝ, |x| ≤ 1 / 4 → 0 < 1 - 2 / 3 * x ∧ 0 < 1 - 2 * x ∧ 0 < faOf νp x ∧ 0 < fdOf νp ηp x :=
  Proofs.sec4_majorant_conv_proved νp ηp hν0 hν hη0 hη

/-- Lemma 4.5(ii): if moreover `y ≤ y₀` and `|ν| ≤ ν⁺ ≤ 2`, then `(∑_{j ≥ 6} |T_j|²/(2j - 1))^{1/2} ≤ N₆`, and the
series converges. -/
theorem lem_4_5_ii (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2) (hy0 : yτ τ ≤ y0) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (νp : ℝ) (hν : ‖nuτ τ c‖ ≤ νp) (hνp : νp ≤ 2) :
    Summable (fun j : ℕ => if 6 ≤ j then ‖TJ τ c j‖ ^ 2 / (2 * (j : ℝ) - 1) else 0) ∧
      Real.sqrt (∑' j : ℕ, if 6 ≤ j then ‖TJ τ c j‖ ^ 2 / (2 * (j : ℝ) - 1) else 0) ≤ N6Of νp :=
  Proofs.lem_4_5_ii_proved τ h1 h2 hy0 c hc νp hν hνp

/-- Lemma 4.5(iii): under the hypotheses of part (ii), `|Ṫ| ≤ √η √(20 + N₆² + 130ϰ)`. The area theorem is a
hypothesis. -/
theorem lem_4_5_iii (hArea : AreaTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ) (h2 : τ < 1 / 2)
    (hy0 : yτ τ ≤ y0) (φ : ℂ → ℂ) (hφ : IsSqrtQuot (fT f τ) φ) (νp : ℝ) (hν : ‖nuτ τ (cOf f τ)‖ ≤ νp)
    (hνp : νp ≤ 2) :
    ‖Tdot τ (cOf f τ) φ‖ ≤
      Real.sqrt (etadef (cOf f τ)) * Real.sqrt (20 + N6Of νp ^ 2 + 130 * edef (cOf f τ)) :=
  Proofs.lem_4_5_iii_proved_from lem_4_5_i lem_4_5_ii hArea f hf τ h1 h2 hy0 φ hφ νp hν hνp

/-- Lemma 4.6: if `|ν| ≤ ν⁺ ≤ 2`, `η ≤ η⁺ ≤ 1` and `(20 + N₆² + 130ϰ)^{1/2} ≤ n⁺`, then `|Π_o(iy)| ≥ Π₋`, and if
`Π₋ > 0`, then `|T - T̂ - Ṫ| ≤ ηΛ`. The area theorem is a hypothesis. The paper's `Π₋` is
the larger one of two lower bounds. Here it is the second one, which does not need de Branges' theorem. -/
theorem lem_4_6 (hArea : AreaTheorem) (f : ℂ → ℂ) (hf : InS f) (τ : ℝ) (h1 : 9 / 20 ≤ τ)
    (h2 : τ ≤ 1 / 2) (hy : 0 < yτ τ) (hy0 : yτ τ ≤ y0) (φ : ℂ → ℂ) (hφ : IsSqrtQuot (fT f τ) φ)
    (νp ηp np : ℝ) (hν : ‖nuτ τ (cOf f τ)‖ ≤ νp) (hνp : νp ≤ 2) (hη : etadef (cOf f τ) ≤ ηp) (hηp : ηp ≤ 1)
    (hn : Real.sqrt (20 + N6Of νp ^ 2 + 130 * edef (cOf f τ)) ≤ np) :
    PiLowOf νp ηp ≤ ‖PiOddSer (coeff (PiF f τ)) (xiτ τ)‖ ∧
      (0 < PiLowOf νp ηp →
        ‖Tser τ (coeff (PiF f τ)) - That τ (cOf f τ) - Tdot τ (cOf f τ) φ‖ ≤ etadef (cOf f τ) * LamOf νp ηp np) :=
  Proofs.lem_4_6_proved_from lem_4_4_iii lem_4_5_iii hArea f hf τ h1 h2 hy hy0 φ hφ νp ηp np hν hνp hη
    hηp hn

/-- The proof of Proposition 4.1: `Λ ≥ 0` on each of the 256 cells. -/
theorem sec4_Lam_nonneg (h48 : CellInequalities) :
    ∀ i : ℕ, i ≤ 255 → 0 ≤ Lam ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) :=
  Proofs.sec4_Lam_nonneg_proved h48

/-- The proof of Proposition 4.1 as an implication. The hypothesis `hzero` is the case `ϰ = 0`, where `Q_f = Q_k`. The
hypothesis `hcell` is the bound `Re Q_f ≥ (16/27)y² + ϰ m(ρ) - y²√(η(20 + N₆² + 130ϰ)) - y²ηΛ` on each cell. With Lemma
4.8 they give Proposition 4.1. The area theorem is a hypothesis: `|c| ≤ 1` places `ρ` in a cell. -/
theorem prop_4_1_from_layer (hArea : AreaTheorem) (h48 : CellInequalities)
    (hzero : ∀ f : ℂ → ℂ, InS f → ∀ τ : ℝ, 9 / 20 ≤ τ → τ < 1 / 2 → edef (cOf f τ) = 0 →
      Q f (-(τ : ℂ) + xiτ τ) (-(τ : ℂ) - xiτ τ) = (Qk τ : ℂ))
    (hcell : ∀ f : ℂ → ℂ, InS f → ∀ τ : ℝ, 9 / 20 ≤ τ → τ < 1 / 2 → yτ τ ≤ y0 → 0 < edef (cOf f τ) →
      ∀ i : ℕ, i ≤ 255 → (i : ℝ) / 256 ≤ etadef (cOf f τ) / edef (cOf f τ) →
        etadef (cOf f τ) / edef (cOf f τ) ≤ ((i : ℝ) + 1) / 256 →
        16 / 27 * ysq τ + edef (cOf f τ) * mρ (etadef (cOf f τ) / edef (cOf f τ)) -
            ysq τ * Real.sqrt (etadef (cOf f τ) * (Mcap ((i : ℝ) / 256) + 130 * edef (cOf f τ))) -
            ysq τ * etadef (cOf f τ) * Lam ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) ≤
          (Q f (-(τ : ℂ) + xiτ τ) (-(τ : ℂ) - xiτ τ)).re) :
    ∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      Real.sin (θ / 2) ^ 2 / 80 ≤ (Q f (zθ θ) (conj (zθ θ))).re :=
  Proofs.prop_4_1_from_layer_proved_from (sec4_Lam_nonneg h48) hArea h48 hzero hcell

/-! ## Section 5: the statements on `2 × 2` matrices -/

/-- Section 5: `s² = z_θ` and `t² = conj z_θ` for `s = 2^{-1/2} e^{iθ/4}` and `t = conj s`. -/
theorem sec5_s_sq (θ : ℝ) : sθ θ ^ 2 = zθ θ ∧ conj (sθ θ) ^ 2 = conj (zθ θ) := Proofs.sec5_s_sq_proved θ

/-- Section 5: for `θ ∈ (0, π]` we have `l₁₁ > 0`, `l₂₂ > 0`, `l₁₁² = (A_o + Re Z_o)/2`, `l₁₁ l₂₁ = Im Z_o / 2` and
`l₂₁² + l₂₂² = (A_o - Re Z_o)/2`. So `ũ, ṽ` have the same Gram matrix as `u, v`. -/
theorem sec5_coords (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    0 < l11 θ ∧ 0 < l22 θ ∧ l11 θ ^ 2 = (Ao + (Zo θ).re) / 2 ∧ l11 θ * l21 θ = (Zo θ).im / 2 ∧
      l21 θ ^ 2 + l22 θ ^ 2 = (Ao - (Zo θ).re) / 2 := Proofs.sec5_coords_proved θ h0 hπ

/-- Section 5: for `θ ∈ (0, π]` the number `χ` is never `0`, and `Q_rel` is an entire function of the three entries of
the symmetric matrix `M`. -/
theorem sec5_chi_qrel_entire (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, chi θ M ≠ 0) ∧ Differentiable ℂ (fun p : ℂ × ℂ × ℂ => Qrel θ (symMat p)) :=
  Proofs.sec5_chi_qrel_entire_proved θ h0 hπ

/-- Section 5: `(s - t)/(s + t) = i tan(θ/4)` for `θ ∈ (0, π]`. -/
theorem sec5_tan_identity (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    (sθ θ - conj (sθ θ)) / (sθ θ + conj (sθ θ)) = I * (Real.tan (θ / 4) : ℂ) := Proofs.sec5_tan_identity_proved θ h0 hπ

/-- The algebra in the proof of Proposition 5.1: with `ϱ = (1 + χ)/(1 - χ)` and `f(z)/f(w) = ϱ²`,
`1 + (p f(z) - q f(w))/(f(z) - f(w)) = 1 + (p ϱ² - q)/(ϱ² - 1)`, and this equals `1 + (p(1 + χ)² - q(1 - χ)²)/(4χ)` and
`1 + (p + q)/2 + (p - q)(χ + χ⁻¹)/4`. -/
theorem sec5_qrel_algebra (p q χ fz fw : ℂ) (hχ0 : χ ≠ 0) (hχ1 : χ ≠ 1) (hfw : fw ≠ 0) (hne : fz ≠ fw)
    (hratio : fz / fw = ((1 + χ) / (1 - χ)) ^ 2) :
    1 + (p * fz - q * fw) / (fz - fw) = 1 + (p * ((1 + χ) / (1 - χ)) ^ 2 - q) / (((1 + χ) / (1 - χ)) ^ 2 - 1) ∧
      1 + (p * ((1 + χ) / (1 - χ)) ^ 2 - q) / (((1 + χ) / (1 - χ)) ^ 2 - 1) =
        1 + (p * (1 + χ) ^ 2 - q * (1 - χ) ^ 2) / (4 * χ) ∧
      1 + (p * (1 + χ) ^ 2 - q * (1 - χ) ^ 2) / (4 * χ) = 1 + (p + q) / 2 + (p - q) * (χ + χ⁻¹) / 4 :=
  Proofs.sec5_qrel_algebra_proved p q χ fz fw hχ0 hχ1 hfw hne hratio

/-- Takagi's factorization of a symmetric complex `2 × 2` matrix (Horn and Johnson, Matrix Analysis, Corollary 4.4.4),
as the proof of Proposition 5.2 uses it: `M = 𝒰 diag(σ₁, σ₂) 𝒰ᵀ` with `𝒰` unitary and `0 ≤ σⱼ ≤ ‖M‖`. -/
theorem sec5_takagi_2x2 (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Mᵀ = M) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ, W * Wᴴ = 1 ∧ ∃ σ₁ σ₂ : ℝ, 0 ≤ σ₁ ∧ 0 ≤ σ₂ ∧ σ₁ ≤ opNorm M ∧
      σ₂ ≤ opNorm M ∧ M = W * Matrix.diagonal ![(σ₁ : ℂ), (σ₂ : ℂ)] * Wᵀ := Proofs.sec5_takagi_2x2_proved M hM

/-- Proposition 5.2: let `Φ` be holomorphic on a neighbourhood of `𝓑` in the space `ℂ³` of symmetric complex `2 × 2`
matrices. Then the minimum of `Re Φ` over `𝓑` is attained at a symmetric unitary matrix. -/
theorem prop_5_2 (Φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (hΦ : HolomorphicNearBall Φ) :
    ∃ M₀ : Matrix (Fin 2) (Fin 2) ℂ, InBall M₀ ∧ IsSymmUnitary M₀ ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ, InBall M → (Φ M₀).re ≤ (Φ M).re := Proofs.prop_5_2_proved Φ hΦ

/-- Lemma 5.3: every symmetric unitary `2 × 2` matrix is `M(α, ψ, ω)` with `α ∈ [0, π/2]` and `ψ, ω ∈ [-π, π]`. Every
`M(α, ψ, ω)` is symmetric and unitary, and `conj M(α, ψ, ω) = M(α, π - ψ, π - ω)`. -/
theorem lem_5_3 :
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, IsSymmUnitary M → ∃ α ψ ω : ℝ, 0 ≤ α ∧ α ≤ Real.pi / 2 ∧
      -Real.pi ≤ ψ ∧ ψ ≤ Real.pi ∧ -Real.pi ≤ ω ∧ ω ≤ Real.pi ∧ M = chart α ψ ω) ∧
      (∀ α ψ ω : ℝ, IsSymmUnitary (chart α ψ ω)) ∧
      ∀ α ψ ω : ℝ, mconj (chart α ψ ω) = chart α (Real.pi - ψ) (Real.pi - ω) := Proofs.lem_5_3_proved

/-- Lemma 5.4, first part: if `Φ(conj M) = conj Φ(M)` on `𝓑`, then the values of `Re Φ` on all symmetric unitary
matrices are its values on the half chart, that is on the `M(α, ψ, ω)` with `0 ≤ α ≤ π/2`, `-π/2 ≤ ψ ≤ π/2` and
`-π ≤ ω ≤ π`. -/
theorem lem_5_4 (Φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (hΦ : ∀ M, InBall M → Φ (mconj M) = conj (Φ M)) :
    {x : ℝ | ∃ M : Matrix (Fin 2) (Fin 2) ℂ, IsSymmUnitary M ∧ x = (Φ M).re} =
      {x : ℝ | ∃ α ψ ω : ℝ, InX α ψ ω ∧ x = (Φ (chart α ψ ω)).re} := Proofs.lem_5_4_proved Φ hΦ

/-- Lemma 5.4, second part: `Q_rel(conj M) = conj Q_rel(M)` for every `θ ∈ (0, π]` and every matrix `M`. -/
theorem lem_5_4_qrel (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Qrel θ (mconj M) = conj (Qrel θ M) := Proofs.lem_5_4_qrel_proved θ h0 hπ M

/-- Corollary 5.5: let `Φ` be holomorphic on a neighbourhood of `𝓑` with `Φ(conj M) = conj Φ(M)` on `𝓑`. If
`Re Φ(M(α, ψ, ω)) > 0` for all `(α, ψ, ω) ∈ [0, π/2] × [-π/2, π/2] × [-π, π]`, then `Re Φ > 0` on `𝓑`. -/
theorem cor_5_5 (Φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) (hhol : HolomorphicNearBall Φ)
    (hsym : ∀ M, InBall M → Φ (mconj M) = conj (Φ M)) (hpos : ∀ α ψ ω : ℝ, InX α ψ ω → 0 < (Φ (chart α ψ ω)).re) :
    ∀ M : Matrix (Fin 2) (Fin 2) ℂ, InBall M → 0 < (Φ M).re := Proofs.cor_5_5_proved Φ hhol hsym hpos

/-- Remark 5.6: at `θ = 60°` the real symmetric unitary matrix `M = [[-cos α, -sin α], [-sin α, cos α]]` with
`α = 0.535` gives `Re Q_rel(M) ≈ -0.078`, here in the form `-0.0785 < Re Q_rel(M) < -0.0775`. -/
theorem rem_5_6 :
    IsSymmUnitary (!![-(Real.cos 0.535 : ℂ), -(Real.sin 0.535 : ℂ); -(Real.sin 0.535 : ℂ), (Real.cos 0.535 : ℂ)]) ∧
      -0.0785 < (Qrel (deg 60)
        (!![-(Real.cos 0.535 : ℂ), -(Real.sin 0.535 : ℂ); -(Real.sin 0.535 : ℂ), (Real.cos 0.535 : ℂ)])).re ∧
      (Qrel (deg 60)
        (!![-(Real.cos 0.535 : ℂ), -(Real.sin 0.535 : ℂ); -(Real.sin 0.535 : ℂ), (Real.cos 0.535 : ℂ)])).re < -0.0775 :=
  Proofs.rem_5_6_proved

/-! ## Section 6 (large angles): elementary statements -/

/-- Section 6: for `θ ∈ [135°, 180°]` the number `c_θ = cos(θ/2)` satisfies `0 ≤ c_θ ≤ sin(π/8) < 383/1000`. -/
theorem sec6_c_bound (θ : ℝ) (h1 : deg 135 ≤ θ) (h2 : θ ≤ deg 180) :
    0 ≤ Real.cos (θ / 2) ∧ Real.cos (θ / 2) ≤ Real.sin (Real.pi / 8) ∧ Real.sin (Real.pi / 8) < 383 / 1000 :=
  Proofs.sec6_c_bound_proved θ h1 h2

/-- Section 6: `sin(π/8) = ½√(2 - √2)`, and `0.38268 < sin(π/8) < 0.38269`. -/
theorem sec6_sin_pi_8 :
    Real.sin (Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 ∧
      (38268 / 100000 : ℝ) < Real.sin (Real.pi / 8) ∧ Real.sin (Real.pi / 8) < 38269 / 100000 :=
  Proofs.sec6_sin_pi_8_proved

/-- Section 6: `277/400 - 173/250 = 1/2000`. -/
theorem sec6_margin_arith : (277 / 400 : ℝ) - 173 / 250 = 1 / 2000 := Proofs.sec6_margin_arith_proved

/-- Section 6: `L = 2A_o = log 3 < π/2`. -/
theorem sec6_L_log3 : 2 * Ao = Real.log 3 ∧ Llog3 = Real.log 3 ∧ Llog3 < Real.pi / 2 := Proofs.sec6_L_log3_proved

/-- Section 6: `u_o = Re Z_o` and `v_o = Im Z_o` at `c_θ = cos(θ/2)`, for `θ ∈ [0, π]`. -/
theorem sec6_ZO_re_im (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    (Zo θ).re = uo (Real.cos (θ / 2)) ∧ (Zo θ).im = vo (Real.cos (θ / 2)) := Proofs.sec6_ZO_re_im_proved θ h0 hπ

/-- Section 6: `|ξ₁|² + |ξ₂|² ≤ 1` for `ξ₁ = 2(σ₊O'₁₁ - σ₋O'₂₂)/L` and `ξ₂ = O'₁₂`, where `L = 2(σ₊ + σ₋)`. Lean writes
`N` for the matrix `O'`. This is more general than in the paper: `σ₊, σ₋ ≥ 0` are any numbers with a positive sum, and
`O'` is any matrix of `𝓑`. -/
theorem sec6_xi_ball (σp σm : ℝ) (hp : 0 ≤ σp) (hm : 0 ≤ σm) (hpos : 0 < σp + σm)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : InBall N) :
    ‖2 * ((σp : ℂ) * N 0 0 - (σm : ℂ) * N 1 1) / (2 * ((σp + σm : ℝ) : ℂ))‖ ^ 2 + ‖N 0 1‖ ^ 2 ≤ 1 :=
  Proofs.sec6_xi_ball_proved σp σm hp hm hpos N hN

/-- Section 6: from `log p = e^{iφ}(Lξ₁ + idξ₂)` and `log q = e^{-iφ}(Lξ₁ - idξ₂)` we get `(p + q)/2 = e^{U*} cos V*`
with `U* = L cos φ ξ₁ - d sin φ ξ₂` and `V* = L sin φ ξ₁ + d cos φ ξ₂`. Lean writes `X, Y` for `Lξ₁, dξ₂`. The identity
holds for every real `φ` and all complex `X, Y`. -/
theorem sec6_psum_cos (φ : ℝ) (X Y : ℂ) :
    (exp (exp ((φ : ℂ) * I) * (X + I * Y)) + exp (exp (-((φ : ℂ) * I)) * (X - I * Y))) / 2 =
      exp ((Real.cos φ : ℂ) * X - (Real.sin φ : ℂ) * Y) * Complex.cos ((Real.sin φ : ℂ) * X + (Real.cos φ : ℂ) * Y) :=
  Proofs.sec6_psum_cos_proved φ X Y

/-- Section 6: the change of variables `ζ₁ = (L sin φ ξ₁ + d cos φ ξ₂)/b₁`, `ζ₂ = (d cos φ ξ₁ - L sin φ ξ₂)/b₁`
satisfies `|ζ₁|² + |ζ₂|² = |ξ₁|² + |ξ₂|²`, and it gives `V* = b₁ζ₁` and `U* = b₂ζ₁ + b₃ζ₂` with
`b₁² = L² sin²φ + d² cos²φ`, `b₂ = (L² - d²) sin φ cos φ / b₁` and `b₃ = Ld/b₁`. This holds for all `L, d > 0`, all real
`φ` and all complex `ξ₁, ξ₂`. -/
theorem sec6_b_change (L d φ : ℝ) (hL : 0 < L) (hd : 0 < d) (ξ₁ ξ₂ : ℂ) :
    let b₁ : ℝ := Real.sqrt (L ^ 2 * Real.sin φ ^ 2 + d ^ 2 * Real.cos φ ^ 2)
    let ζ₁ : ℂ := ((L * Real.sin φ : ℂ) * ξ₁ + (d * Real.cos φ : ℂ) * ξ₂) / b₁
    let ζ₂ : ℂ := ((d * Real.cos φ : ℂ) * ξ₁ - (L * Real.sin φ : ℂ) * ξ₂) / b₁
    ‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2 = ‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2 ∧
      (L * Real.sin φ : ℂ) * ξ₁ + (d * Real.cos φ : ℂ) * ξ₂ = (b₁ : ℂ) * ζ₁ ∧
      (L * Real.cos φ : ℂ) * ξ₁ - (d * Real.sin φ : ℂ) * ξ₂ =
        (((L ^ 2 - d ^ 2) * Real.sin φ * Real.cos φ / b₁ : ℝ) : ℂ) * ζ₁ + ((L * d / b₁ : ℝ) : ℂ) * ζ₂ :=
  Proofs.sec6_b_change_proved L d φ hL hd ξ₁ ξ₂

/-- Section 6: for `θ ∈ [135°, 180°]`, `φ = arg Z_o`, `σ± = (A_o ± |Z_o|)/2`, `d = 4√(σ₊σ₋)` and `L = log 3`, the
numbers `b₁, b₂, b₃` of the change of variables are the numbers of Lemma 6.2 at `c_θ = cos(θ/2)`. They satisfy `b₁ > 0`,
`b₂ ≥ 0`, `b₃ ≥ 0` and `b₁ ≤ L < π/2`. -/
theorem sec6_b_values (θ : ℝ) (h1 : deg 135 ≤ θ) (h2 : θ ≤ deg 180) :
    let φ := Complex.arg (Zo θ)
    let d := 4 * Real.sqrt ((Ao + ‖Zo θ‖) / 2 * ((Ao - ‖Zo θ‖) / 2))
    let c := Real.cos (θ / 2)
    0 < b1 c ∧ Real.sqrt (Llog3 ^ 2 * Real.sin φ ^ 2 + d ^ 2 * Real.cos φ ^ 2) = b1 c ∧
      (Llog3 ^ 2 - d ^ 2) * Real.sin φ * Real.cos φ / b1 c = b2 c ∧ Llog3 * d / b1 c = b3 c ∧
      0 ≤ b2 c ∧ 0 ≤ b3 c ∧ b1 c ≤ Llog3 ∧ Llog3 < Real.pi / 2 := Proofs.sec6_b_values_proved θ h1 h2

/-- Section 6, the reasons for `b₁ ≤ L`: for `θ ∈ [135°, 180°]` the point `z_θ` lies in the closed first quadrant and
`0 ≤ φ ≤ π/2`. Moreover `d ≤ 2(σ₊ + σ₋) = L`, by the inequality between the arithmetic and geometric means, and
`L² - d² ≥ 0`. The letters are those of `sec6_b_values`. -/
theorem sec6_phi_d_range (θ : ℝ) (h1 : deg 135 ≤ θ) (h2 : θ ≤ deg 180) :
    let φ := Complex.arg (Zo θ)
    let σp := (Ao + ‖Zo θ‖) / 2
    let σm := (Ao - ‖Zo θ‖) / 2
    let d := 4 * Real.sqrt (σp * σm)
    0 ≤ (zθ θ).re ∧ 0 ≤ (zθ θ).im ∧ 0 ≤ φ ∧ φ ≤ Real.pi / 2 ∧
      d ≤ 2 * (σp + σm) ∧ 2 * (σp + σm) = Llog3 ∧ 0 ≤ Llog3 ^ 2 - d ^ 2 := Proofs.sec6_phi_d_range_proved θ h1 h2

/-- Section 6: `|log cos v| ≤ -log cos |v|` for complex `v` with `|v| < π/2`, with the principal logarithm. -/
theorem sec6_logcos (v : ℂ) (hv : ‖v‖ < Real.pi / 2) :
    ‖log (Complex.cos v)‖ ≤ -Real.log (Real.cos ‖v‖) := Proofs.sec6_logcos_proved v hv

/-- Section 6: if `b₁, b₂, b₃ ≥ 0`, `b₁ < π/2` and `|ζ₁|² + |ζ₂|² ≤ 1`, then `ℓ₊ = b₂ζ₁ + b₃ζ₂ + log cos(b₁ζ₁)`
satisfies `|ℓ₊| ≤ b₂r₁ + b₃√(1 - r₁²) - log cos(b₁r₁)` with `r₁ = |ζ₁| ∈ [0, 1]`. -/
theorem sec6_Wbound_finite (b₁ b₂ b₃ : ℝ) (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (h3 : 0 ≤ b₃) (hb : b₁ < Real.pi / 2)
    (ζ₁ ζ₂ : ℂ) (hζ : ‖ζ₁‖ ^ 2 + ‖ζ₂‖ ^ 2 ≤ 1) :
    ‖ζ₁‖ ≤ 1 ∧
      ‖(b₂ : ℂ) * ζ₁ + (b₃ : ℂ) * ζ₂ + log (Complex.cos ((b₁ : ℂ) * ζ₁))‖ ≤
        b₂ * ‖ζ₁‖ + b₃ * Real.sqrt (1 - ‖ζ₁‖ ^ 2) - Real.log (Real.cos (b₁ * ‖ζ₁‖)) :=
  Proofs.sec6_Wbound_finite_proved b₁ b₂ b₃ h1 h2 h3 hb ζ₁ ζ₂ hζ

/-- Section 6: on the disc `|ℓ₊| ≤ ϖ = 211/200` we have `Re e^{ℓ₊} > 277/800`. Lean writes `W` for `ℓ₊`. -/
theorem sec6_expW_bound (W : ℂ) (hW : ‖W‖ ≤ Tfar) : 277 / 800 < (exp W).re := Proofs.sec6_expW_bound_proved W hW

/-- Section 6: with `ϖ = 211/200` the function `γ - ϖ sin γ` is strictly convex on `[0, π]` and vanishes at `0`, and
there is exactly one `γ ∈ (0, π)` with `γ = ϖ sin γ`. -/
theorem sec6_gamma_unique :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) Real.pi) (fun γ : ℝ => γ - Tfar * Real.sin γ) ∧
    (0 : ℝ) - Tfar * Real.sin 0 = 0 ∧
    ∃! γ : ℝ, γ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ γ = Tfar * Real.sin γ := Proofs.sec6_gamma_unique_proved

/-- Section 6: for `θ ∈ [135°, 180°]`, `c_θ = cos(θ/2)`, `ε = π - θ` and `z = z_θ` we have
`e^{-iε} = 1 - 2c_θ² - 2ic_θ√(1 - c_θ²)`, `z² = -¼e^{-iε}`, `A_R = Re(e^{iε} z²/(1 - z²)²)` and
`B_R = Re(-e^{iε} log(1 - z²))`. Lean writes `xfar` for `¼`. -/
theorem sec6_A0B0_closed (θ : ℝ) (h1 : deg 135 ≤ θ) (h2 : θ ≤ deg 180) :
    emeps (Real.cos (θ / 2)) = exp (-(((Real.pi - θ : ℝ) : ℂ) * I)) ∧
      zθ θ ^ 2 = -(xfar : ℂ) * exp (-(((Real.pi - θ : ℝ) : ℂ) * I)) ∧
      A0 (Real.cos (θ / 2)) = (exp (((Real.pi - θ : ℝ) : ℂ) * I) * (zθ θ ^ 2 / (1 - zθ θ ^ 2) ^ 2)).re ∧
      B0 (Real.cos (θ / 2)) = (exp (((Real.pi - θ : ℝ) : ℂ) * I) * (-log (1 - zθ θ ^ 2))).re :=
  Proofs.sec6_A0B0_closed_proved θ h1 h2

/-- Section 6: `A_R = Re(-4/(4 + e^{-iε})²)`, the formula of the paper, for every `c`. The definition `A0` writes the
same number as `Re(-x/(1 + x e^{-iε})²)` with `x = ¼`. -/
theorem sec6_A0_printed (c : ℝ) : A0 c = (-4 / (4 + emeps c) ^ 2).re := Proofs.sec6_A0_printed_proved c

/-- Section 6: at `c_θ = 0`, that is `θ = 180°`, the left side in Lemma 6.4 is about `0.6912`. Here: it lies between
`0.69115` and `0.69125`. -/
theorem sec6_value_180 : 0.69115 < Rbound 0 ∧ Rbound 0 < 0.69125 := Proofs.sec6_value_180_proved

/-! ## Section 7 (middle angles): the statements on finite matrices -/

/-- Lemma 7.2: for `θ ∈ (0, π]` the functions `Δ`, `U` and `R` are holomorphic on `{‖M‖ < π/log 9}`, an open set of
symmetric matrices that contains `𝓑` because `π/log 9 > 1`. There `iU(conj M) = conj(iU(M))` and
`R(conj M) = conj R(M)`. -/
theorem lem_7_2 (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    1 < Real.pi / Real.log 9 ∧ IsOpen {p : ℂ × ℂ × ℂ | opNorm (symMat p) < Real.pi / Real.log 9} ∧
      DifferentiableOn ℂ (fun p => Delta θ (symMat p)) {p | opNorm (symMat p) < Real.pi / Real.log 9} ∧
      DifferentiableOn ℂ (fun p => Ufun θ (symMat p)) {p | opNorm (symMat p) < Real.pi / Real.log 9} ∧
      DifferentiableOn ℂ (fun p => Rfun θ (symMat p)) {p | opNorm (symMat p) < Real.pi / Real.log 9} ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Mᵀ = M → opNorm M < Real.pi / Real.log 9 →
        I * Ufun θ (mconj M) = conj (I * Ufun θ M) ∧ Rfun θ (mconj M) = conj (Rfun θ M) := Proofs.lem_7_2_proved θ h0 hπ

/-- The finite form of Lemma 7.4: let `E` be a complex `N × N` matrix with `|yᵀ E x| ≤ ‖x‖ ‖y‖` for all real `x, y`, let
`𝒲` be a real `N × 4` matrix, `J = λJ₁ + μJ₂`, and `P` real, symmetric and positive definite. Then
`|tr(E 𝒲 J 𝒲ᵀ)| ≤ tr(𝒲ᵀ𝒲 K)` with `K = ½(P + J P⁻¹ J)`. -/
theorem sec7_trace_bound (N : ℕ) (E : Matrix (Fin N) (Fin N) ℂ)
    (hE : ∀ x y : Fin N → ℝ, ‖(fun i => (y i : ℂ)) ⬝ᵥ (E *ᵥ (fun i => (x i : ℂ)))‖ ≤
      Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2))
    (W : Matrix (Fin N) (Fin 4) ℝ) (lam mu : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : P.PosDef) :
    ‖Matrix.trace (E * (W * Jmat lam mu * Wᵀ).map (↑))‖ ≤ Matrix.trace (Wᵀ * W * Kmat lam mu P) :=
  Proofs.sec7_trace_bound_proved N E hE W lam mu P hP

/-- Section 7: the leading principal minors of `P` are `8473/5000`, `499588663/10⁸`, `1317395036843/10¹²` and
`125044355055249/(2·10¹⁵)`. All are positive, and `P` is positive definite. -/
theorem sec7_P_minors :
    (Pmat.submatrix (Fin.castLE (by norm_num : 1 ≤ 4)) (Fin.castLE (by norm_num : 1 ≤ 4))).det = 8473 / 5000 ∧
      (Pmat.submatrix (Fin.castLE (by norm_num : 2 ≤ 4)) (Fin.castLE (by norm_num : 2 ≤ 4))).det =
        499588663 / 10 ^ 8 ∧
      (Pmat.submatrix (Fin.castLE (by norm_num : 3 ≤ 4)) (Fin.castLE (by norm_num : 3 ≤ 4))).det =
        1317395036843 / 10 ^ 12 ∧
      Pmat.det = 125044355055249 / (2 * 10 ^ 15) ∧ Pmat.PosDef := Proofs.sec7_P_minors_proved

/-- Section 7: the matrix `K` has rational entries, and `C_P(θ)` is a linear combination with rational coefficients of
the nine numbers `A_e`, `Re Z_e`, `Im Z_e`, `L_e`, `Re L_z`, `Im L_z`, `M_e`, `Re M_z`, `Im M_z`. -/
theorem sec7_CP_linear :
    (∃ Kq : Matrix (Fin 4) (Fin 4) ℚ, Kmat (4 / 5) (1 / 2) Pmat = Kq.map (↑)) ∧
      ∃ q : Fin 9 → ℚ, ∀ θ : ℝ, CP θ (4 / 5) (1 / 2) Pmat =
        q 0 * Ae + q 1 * (Ze θ).re + q 2 * (Ze θ).im + q 3 * Le + q 4 * (Lz θ).re + q 5 * (Lz θ).im +
          q 6 * Me + q 7 * (Mz θ).re + q 8 * (Mz θ).im := Proofs.sec7_CP_linear_proved

/-- Section 7: the linear combination of `sec7_CP_linear` with the nine rational coefficients of the paper, for
`λ = 4/5`, `μ = ½` and the matrix `P` of the paper. -/
theorem sec7_CP_explicit (θ : ℝ) :
    CP θ (4 / 5) (1 / 2) Pmat =
      130963453301025393 / 55575268913444000 * Ae - 183920349380321459 / 277876344567220000 * (Ze θ).re +
        95947301639073811 / 277876344567220000 * (Ze θ).im - 917139083085913 / 8336290337016600 * Le -
        6145773526217781 / 69469086141805000 * (Lz θ).re + 282896396731486619 / 833629033701660000 * (Lz θ).im +
        225798938136139847 / 1250443550552490000 * Me + 3679103289741521 / 39696620652460000 * (Mz θ).re -
        10747725795500707 / 312610887638122500 * (Mz θ).im := Proofs.sec7_CP_explicit_proved θ

/-- Proposition 7.5(i): for `θ ∈ (0, π]` the function `F` is holomorphic on a neighbourhood of `𝓑`, and
`F(conj M) = conj F(M)` on `𝓑`. -/
theorem prop_7_5_i (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    HolomorphicNearBall (Ffun θ) ∧ ∀ M, InBall M → Ffun θ (mconj M) = conj (Ffun θ M) :=
  Proofs.prop_7_5_i_proved θ h0 hπ

/-- Lemma 7.6(i): `Φ_F > 0` on `[50.3°, 90°] × 𝓧`. The hypotheses are the checks on the five bands `[50.3, 55]`,
`[55, 60]`, `[60, 70]`, `[70, 80]` and `[80, 90]`, which cover the range. -/
theorem lem_7_6_i (h1 : Check_7_6_band01) (h2 : Check_7_6_band02) (h3 : Check_7_6_band03) (h4 : Check_7_6_band04)
    (h5 : Check_7_6_band05) : ∀ θ : ℝ, 50.3 ≤ θ → θ ≤ 90 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiS θ α ψ ω :=
  Proofs.lem_7_6_i_proved h1 h2 h3 h4 h5

/-- Lemma 7.6(ii): `Φ_rel > 0` on `[90°, 135°] × 𝓧`. The hypotheses are the checks on the six bands `[90, 95]`,
`[95, 100]`, `[100, 105]`, `[105, 115]`, `[115, 125]` and `[125, 135]`, which cover the range. -/
theorem lem_7_6_ii (h6 : Check_7_6_band06) (h7 : Check_7_6_band07) (h8 : Check_7_6_band08)
    (h9 : Check_7_6_band09) (h10 : Check_7_6_band10) (h11 : Check_7_6_band11) :
    ∀ θ : ℝ, 90 ≤ θ → θ ≤ 135 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiP θ α ψ ω :=
  Proofs.lem_7_6_ii_proved h6 h7 h8 h9 h10 h11

/-! ## Sections 5 to 7: the statements with the Grunsky matrix -/

/-- Section 5: `a(conj s) = conj a(s)` in every entry, for every `s`. The same holds for `a_e` and `b_e`. -/
theorem sec5_a_conj (s : ℂ) (n : ℕ) :
    aOdd (conj s) n = conj (aOdd s n) ∧ aEven (conj s) n = conj (aEven s n) ∧ bEven (conj s) n = conj (bEven s n) :=
  Proofs.sec5_a_conj_proved s n

/-- Section 5: for `u = Re a(s)` and `v = Im a(s)` at `s = 2^{-1/2} e^{iθ/4}`, `uᵀu = (A_o + Re Z_o)/2`,
`vᵀv = (A_o - Re Z_o)/2` and `uᵀv = Im Z_o / 2`. -/
theorem sec5_uv_gram (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    HasSum (fun n => uvec θ n ^ 2) ((Ao + (Zo θ).re) / 2) ∧ HasSum (fun n => vvec θ n ^ 2) ((Ao - (Zo θ).re) / 2) ∧
      HasSum (fun n => uvec θ n * vvec θ n) ((Zo θ).im / 2) := Proofs.sec5_uv_gram_proved θ h0 hπ

/-- Section 5: the matrix `V` has orthonormal columns, `u = V ũ`, `v = V ṽ`, and `O₂ = Vᵀ O V` is symmetric with
`‖O₂‖ ≤ 1`. The strong Grunsky inequality is a hypothesis. -/
theorem sec5_O2_contraction (hG : GrunskyInequalityS) (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h)
    (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    (∀ i j : Fin 2, HasSum (fun n => Vcol θ i n * Vcol θ j n) (if i = j then 1 else 0)) ∧
      (∀ n, uvec θ n = l11 θ * Vcol θ 0 n) ∧ (∀ n, vvec θ n = l21 θ * Vcol θ 0 n + l22 θ * Vcol θ 1 n) ∧
      InBall (O2 γ θ) :=
  Proofs.sec5_O2_contraction_proved_from sec3_grunsky_unique sec3_blocks_compressions sec5_uv_gram sec5_coords hG f h
    hf hh γ hγ θ h0 hπ

/-- Section 5: `uᵀOu`, `vᵀOv` and `uᵀOv` are the numbers `m_uu`, `m_vv` and `m_uv` of the matrix `M = O₂`. -/
theorem sec5_O2_entries (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ)
    (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    bilinf (fun n => (uvec θ n : ℂ)) (Oblock γ) (fun n => (uvec θ n : ℂ)) = cA θ (O2 γ θ) ∧
      bilinf (fun n => (vvec θ n : ℂ)) (Oblock γ) (fun n => (vvec θ n : ℂ)) = cB θ (O2 γ θ) ∧
      bilinf (fun n => (uvec θ n : ℂ)) (Oblock γ) (fun n => (vvec θ n : ℂ)) = cC θ (O2 γ θ) :=
  Proofs.sec5_O2_entries_proved_from sec5_coords f h hf hh γ hγ θ h0 hπ

/-- Proposition 5.1: for every `f ∈ 𝒮` and `θ ∈ (0, π]`, `Q_f(z_θ, conj z_θ) = Q_rel(O₂)`. Here `γ` are the Grunsky
coefficients of the odd square root `h` of `f`. -/
theorem prop_5_1 (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ)
    (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) : Q f (zθ θ) (conj (zθ θ)) = Qrel θ (O2 γ θ) :=
  Proofs.prop_5_1_proved_from lem_3_1_i sec3_grunsky_unique sec5_coords f h hf hh γ hγ θ h0 hπ

/-- Section 5: if, for a given `θ`, `Re Q_rel > 0` on `𝓑`, then `Re Q_f(z_θ, conj z_θ) > 0` for every `f ∈ 𝒮`. The power
series on the bidisc and the strong Grunsky inequality are hypotheses. -/
theorem sec5_relaxation (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi)
    (hpos : ∀ M, InBall M → 0 < (Qrel θ M).re) : ∀ f : ℂ → ℂ, InS f → 0 < (Q f (zθ θ) (conj (zθ θ))).re :=
  Proofs.sec5_relaxation_proved_from sec3_oddroot_exists sec3_grunsky_exists lem_3_1_i sec3_blocks_compressions
    sec5_uv_gram sec5_coords hB hG θ h0 hπ hpos

/-- Lemma 6.3: for `f ∈ 𝒮` and distinct `z, w ∈ 𝔻`, `Q_f(z, w) - p(z) - p(w) = β(z)ᵀ C(f) α(w) + β(w)ᵀ C(f) α(z)`. -/
theorem lem_6_3 (f : ℂ → ℂ) (hf : InS f) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff f γ) (z w : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) (hzw : z ≠ w) :
    Q f z w - pfun f z - pfun f w =
      bilinf (betaV z) (Cmat γ) (alphaV w) + bilinf (betaV w) (Cmat γ) (alphaV z) :=
  Proofs.lem_6_3_proved f hf γ hγ z w hz hw hzw

/-- Section 6: the right side of Lemma 6.3 is `∑_{n,m ≥ 1} (n + m) γ_{nm}(f) zⁿ wᵐ`, the form in which Barnard has the
identity (R. W. Barnard 1978). The other statements do not use it. -/
theorem sec6_barnard_series (f : ℂ → ℂ) (hf : InS f) (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff f γ) (z w : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    bilinf (betaV z) (Cmat γ) (alphaV w) + bilinf (betaV w) (Cmat γ) (alphaV z) =
      ∑' nm : ℕ × ℕ, ((nm.1 : ℂ) + nm.2) * γ nm.1 nm.2 * z ^ nm.1 * w ^ nm.2 :=
  Proofs.sec6_barnard_series_proved_from sec3_grunsky_unique f hf γ hγ z w hz hw

/-- Section 6: for `|z| = ½`, `U_R = ‖β(z)‖² = 4/9`, `V_R = ‖α(z)‖² = log(4/3)`, `β(z)ᵀβ(z) = z²/(1 - z²)²` and
`α(z)ᵀα(z) = -log(1 - z²)`. Moreover `α(conj z) = conj α(z)` and `β(conj z) = conj β(z)`. -/
theorem sec6_UV_values (z : ℂ) (hz : ‖z‖ = 1 / 2) :
    HasSum (fun n => ‖betaV z n‖ ^ 2) U0 ∧ HasSum (fun n => ‖alphaV z n‖ ^ 2) V0 ∧
      HasSum (fun n => betaV z n ^ 2) (z ^ 2 / (1 - z ^ 2) ^ 2) ∧ HasSum (fun n => alphaV z n ^ 2) (-log (1 - z ^ 2)) ∧
      ∀ n, alphaV (conj z) n = conj (alphaV z n) ∧ betaV (conj z) n = conj (betaV z n) :=
  Proofs.sec6_UV_values_proved z hz

/-- Section 6: for `f ∈ 𝒮`, `θ ∈ [135°, 180°]`, `z = z_θ` and `w = conj z_θ`, the number `R_f = Q_f(z, w) - p(z) - p(w)`
satisfies `|R_f| ≤ √((U_R + A_R)(V_R + B_R)) + √((U_R - A_R)(V_R - B_R))`. The power series on the bidisc and the strong
Grunsky inequality are hypotheses. -/
theorem sec6_Rf_bound (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) (f : ℂ → ℂ) (hf : InS f) (θ : ℝ)
    (h1 : deg 135 ≤ θ) (h2 : θ ≤ deg 180) :
    ‖Q f (zθ θ) (conj (zθ θ)) - pfun f (zθ θ) - pfun f (conj (zθ θ))‖ ≤ Rbound (Real.cos (θ / 2)) :=
  Proofs.sec6_Rf_bound_proved_from sec3_grunsky_exists sec3_cauchy sec6_UV_values sec6_A0B0_closed hB hG f hf θ h1 h2

/-- Section 6: `σ₋ > 0` and `σ₊ > 0` for `θ ∈ (0, π]`. -/
theorem sec6_sigma_pos : ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → 0 < sigM θ ∧ 0 < sigP θ := Proofs.sec6_sigma_pos_proved

/-- Section 6: for `f ∈ 𝒮` and `θ ∈ [135°, 180°]` there is a symmetric matrix `O'` with `‖O'‖ ≤ 1`,
`log p = e^{iφ}(Lξ₁ + idξ₂)` and `log q = e^{-iφ}(Lξ₁ - idξ₂)`, where `Lξ₁ = 2(σ₊O'₁₁ - σ₋O'₂₂)` and `ξ₂ = O'₁₂`. The
statement has `p` and `q` as the exponentials of the right sides, and Lean writes `N` for `O'`. The power series on the
bidisc and the strong Grunsky inequality are hypotheses. -/
theorem sec6_logp_logq (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) (f : ℂ → ℂ) (hf : InS f) (θ : ℝ)
    (h1 : deg 135 ≤ θ) (h2 : θ ≤ deg 180) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℂ, InBall N ∧
      pfun f (zθ θ) = exp (exp ((phiFar θ : ℂ) * I) *
        (2 * ((sigP θ : ℂ) * N 0 0 - (sigM θ : ℂ) * N 1 1) + I * ((dFar θ : ℂ) * N 0 1))) ∧
      pfun f (conj (zθ θ)) = exp (exp (-((phiFar θ : ℂ) * I)) *
        (2 * ((sigP θ : ℂ) * N 0 0 - (sigM θ : ℂ) * N 1 1) - I * ((dFar θ : ℂ) * N 0 1))) :=
  Proofs.sec6_logp_logq_proved_from sec3_oddroot_exists sec3_oddroot_mem_S sec3_grunsky_exists sec3_cauchy
    sec3_blocks_compressions lem_3_1_iii eq_gram hB hG f hf θ h1 h2

/-- Section 6: for `f ∈ 𝒮` and `θ ∈ [135°, 180°]`, `Re(p + q) > 277/400`. The power series on the bidisc and the strong
Grunsky inequality are hypotheses. -/
theorem eq_psum (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) (f : ℂ → ℂ) (hf : InS f)
    (θ : ℝ) (h1 : deg 135 ≤ θ) (h2 : θ ≤ deg 180) :
    277 / 400 < (pfun f (zθ θ) + pfun f (conj (zθ θ))).re :=
  Proofs.eq_psum_proved_from sec3_oddroot_exists sec3_oddroot_mem_S sec3_grunsky_exists sec3_cauchy
    sec3_blocks_compressions lem_3_1_iii eq_gram sec6_psum_cos sec6_xi_ball sec6_b_change sec6_b_values
    sec6_Wbound_finite sec6_expW_bound hB hG Proofs.lem_6_2_proved f hf θ h1 h2

/-- The proof of Proposition 6.1 as an implication: from `Re(p + q) > 277/400` and `|R_f| < 173/250` we get
`Re Q_f(z, w) ≥ Re(p + q) - |R_f| > 277/400 - 173/250 = 1/2000`. -/
theorem prop_6_1_from_layer
    (hpsum : ∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, deg 135 ≤ θ → θ ≤ deg 180 →
      277 / 400 < (pfun f (zθ θ) + pfun f (conj (zθ θ))).re)
    (hR : ∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, deg 135 ≤ θ → θ ≤ deg 180 →
      ‖Q f (zθ θ) (conj (zθ θ)) - pfun f (zθ θ) - pfun f (conj (zθ θ))‖ < 173 / 250) :
    ∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, deg 135 ≤ θ → θ ≤ deg 180 → 1 / 2000 < (Q f (zθ θ) (conj (zθ θ))).re :=
  Proofs.prop_6_1_from_layer_proved hpsum hR

/-- Section 7: `b_e(s) = s (d/ds) a_e(s)` in every entry. -/
theorem sec7_be_deriv (s : ℂ) (n : ℕ) : bEven s n = s * deriv (fun x => aEven x n) s := Proofs.sec7_be_deriv_proved s n

/-- Lemma 7.3: for `f ∈ 𝒮`, `θ ∈ (0, π]` and the even block `E` of the Grunsky matrix of `h`,
`U(O₂) = (a_e(s) - a_e(t))ᵀ E (a_e(s) + a_e(t))` and `R(O₂) = b_e(s)ᵀ E a_e(t) + b_e(t)ᵀ E a_e(s)`. The power series on
the bidisc and the strong Grunsky inequality are hypotheses. -/
theorem lem_7_3 (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h)
    (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    Ufun θ (O2 γ θ) = bilinf (fun n => aEven (sθ θ) n - aEven (conj (sθ θ)) n) (Eblock γ)
        (fun n => aEven (sθ θ) n + aEven (conj (sθ θ)) n) ∧
      Rfun θ (O2 γ θ) = bilinf (bEven (sθ θ)) (Eblock γ) (aEven (conj (sθ θ))) +
        bilinf (bEven (conj (sθ θ))) (Eblock γ) (aEven (sθ θ)) :=
  Proofs.lem_7_3_proved_from lem_3_1_i lem_3_1_ii lem_3_1_iii sec3_OE_contractions sec5_O2_entries sec3_grunsky_exists
    eq_Kf lem_6_3 prop_5_1 hB hG f h hf hh γ hγ θ h0 hπ

/-- Section 7: with `a_e(s) = u_e + i v_e` and `b_e(s) = β₀ + iβ₁`, `iU(O₂) = -4 u_eᵀ E v_e` and
`R(O₂) = 2(β₀ᵀ E u_e + β₁ᵀ E v_e)`. The power series on the bidisc and the strong Grunsky inequality are hypotheses. -/
theorem eq_UR (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h)
    (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    I * Ufun θ (O2 γ θ) =
        -4 * bilinf (fun n => (wEven θ 0 n : ℂ)) (Eblock γ) (fun n => (wEven θ 1 n : ℂ)) ∧
      Rfun θ (O2 γ θ) = 2 * (bilinf (fun n => (wEven θ 2 n : ℂ)) (Eblock γ) (fun n => (wEven θ 0 n : ℂ)) +
        bilinf (fun n => (wEven θ 3 n : ℂ)) (Eblock γ) (fun n => (wEven θ 1 n : ℂ))) :=
  Proofs.eq_UR_proved_from lem_3_1_i lem_3_1_ii lem_3_1_iii sec3_OE_contractions sec5_O2_entries sec3_grunsky_exists
    eq_Kf lem_6_3 prop_5_1 hB hG f h hf hh γ hγ θ h0 hπ

/-- Section 7: the matrix `G(θ)` is the Gram matrix of the four real vectors `u_e, v_e, β₀, β₁`. -/
theorem sec7_gram (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    ∀ i j : Fin 4, HasSum (fun n => wEven θ i n * wEven θ j n) (Gram θ i j) := Proofs.sec7_gram_proved θ h0 hπ

/-- Lemma 7.4: for real `λ, μ`, a real symmetric positive definite matrix `P`, `f ∈ 𝒮` and `θ ∈ (0, π]`,
`|λ iU(O₂) - μ R(O₂)| ≤ C_P(θ)`. The power series on the bidisc and the strong Grunsky inequality are hypotheses. -/
theorem lem_7_4 (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h)
    (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) (lam mu : ℝ)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : P.PosDef) :
    ‖(lam : ℂ) * (I * Ufun θ (O2 γ θ)) - (mu : ℂ) * Rfun θ (O2 γ θ)‖ ≤ CP θ lam mu P :=
  Proofs.lem_7_4_proved_from lem_3_1_i lem_3_1_ii lem_3_1_iii sec3_OE_contractions sec5_O2_entries sec3_grunsky_exists
    eq_Kf lem_6_3 prop_5_1 sec7_gram hB hG f h hf hh γ hγ θ h0 hπ lam mu P hP

/-- Proposition 7.5(ii): for every `f ∈ 𝒮` and `θ ∈ (0, π]`, `Re F(O₂) ≤ Re Q_f(z_θ, conj z_θ)`. The power series on the
bidisc and the strong Grunsky inequality are hypotheses. -/
theorem prop_7_5_ii (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) (f h : ℂ → ℂ) (hf : InS f) (hh : IsOddRoot f h)
    (γ : ℕ → ℕ → ℂ) (hγ : IsGrunskyCoeff h γ) (θ : ℝ) (h0 : 0 < θ) (hπ : θ ≤ Real.pi) :
    (Ffun θ (O2 γ θ)).re ≤ (Q f (zθ θ) (conj (zθ θ))).re :=
  Proofs.prop_7_5_ii_proved_from lem_3_1_i lem_3_1_ii lem_3_1_iii sec3_OE_contractions sec5_O2_entries
    sec3_grunsky_exists eq_Kf lem_6_3 prop_5_1 sec7_gram hB hG f h hf hh γ hγ θ h0 hπ

/-- Section 5: not every matrix of `𝓑` comes from a univalent function. At `θ = 60°` some `M ∈ 𝓑` is not the matrix `O₂`
of any `f ∈ 𝒮`. The proof uses the matrix of Remark 5.6 and Proposition 7.5(ii). The power series on the bidisc, the
strong Grunsky inequality and the band `[55°, 60°]` of Lemma 7.6(i) are hypotheses. -/
theorem sec5_not_all_from_S (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) (h2 : Check_7_6_band02) :
    ∃ M, InBall M ∧ ∀ f h : ℂ → ℂ, InS f → IsOddRoot f h → ∀ γ : ℕ → ℕ → ℂ, IsGrunskyCoeff h γ →
      O2 γ (deg 60) ≠ M :=
  Proofs.sec5_not_all_from_S_proved_from rem_5_6 prop_7_5_ii lem_3_1_i sec3_grunsky_unique sec5_coords hB hG h2

/-- The proof of Proposition 7.1 as an implication. The hypothesis `hrep` says that every `Q_f(z_θ, conj z_θ)` is
`Q_rel(M)` for some `M ∈ 𝓑` with `Re F(M) ≤ Re Q_f(z_θ, conj z_θ)`, as in Propositions 5.1 and 7.5. The hypotheses `hs`
and `hp` are the two parts of Lemma 7.6. The proof uses Corollary 5.5. -/
theorem prop_7_1_from_layer
    (hrep : ∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → ∃ M, InBall M ∧
      Q f (zθ θ) (conj (zθ θ)) = Qrel θ M ∧ (Ffun θ M).re ≤ (Q f (zθ θ) (conj (zθ θ))).re)
    (hs : ∀ θ : ℝ, 50.3 ≤ θ → θ ≤ 90 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiS θ α ψ ω)
    (hp : ∀ θ : ℝ, 90 ≤ θ → θ ≤ 135 → ∀ α ψ ω : ℝ, InX α ψ ω → 0 < PhiP θ α ψ ω) :
    ∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, deg 50.3 ≤ θ → θ ≤ deg 135 → 0 < (Q f (zθ θ) (conj (zθ θ))).re :=
  Proofs.prop_7_1_from_layer_proved hrep hs hp

/-! ## The three ranges of angles -/

/-- Proposition 4.1: for every `f ∈ 𝒮` and every `θ ∈ (0, θ₀]`, `Re Q_f(z_θ, conj z_θ) ≥ sin²(θ/2)/80`. The area
theorem and Lemma 4.8 are hypotheses, which the library proves. The paper
also uses de Branges' theorem, for the bound `1 - ς` in Lemma 4.6, which is not needed. -/
theorem prop_4_1 (hArea : AreaTheorem) (h48 : CellInequalities) :
    ∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
    Real.sin (θ / 2) ^ 2 / 80 ≤ (Q f (zθ θ) (conj (zθ θ))).re :=
  Proofs.prop_4_1_proved_from prop_4_1_from_layer sec4_e_zero sec4_Gtau sec4_majorant_split lem_4_3 lem_4_5_iii lem_4_6
    hArea h48

/-- Proposition 6.1: for every `f ∈ 𝒮` and every `θ ∈ [135°, 180°]`, `Re Q_f(z_θ, conj z_θ) > 1/2000`. The power series
on the bidisc and the strong Grunsky inequality are hypotheses. -/
theorem prop_6_1 (hB : BidiscPowerSeries) (hG : GrunskyInequalityS) :
    ∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, deg 135 ≤ θ → θ ≤ deg 180 →
    1 / 2000 < (Q f (zθ θ) (conj (zθ θ))).re :=
  prop_6_1_from_layer (fun f hf θ h1 h2 => eq_psum hB hG f hf θ h1 h2)
    (fun f hf θ h1 h2 => lt_of_le_of_lt (sec6_Rf_bound hB hG f hf θ h1 h2)
      (Proofs.lem_6_4_proved _ (sec6_c_bound θ h1 h2).1 ((sec6_c_bound θ h1 h2).2.1.trans (sec6_c_bound θ h1
          h2).2.2.le)))

/-- Proposition 7.1: for every `f ∈ 𝒮` and every `θ ∈ [50.3°, 135°]`, `Re Q_f(z_θ, conj z_θ) > 0`. The power series on
the bidisc, the strong Grunsky inequality and the two parts of Lemma 7.6 are hypotheses. -/
theorem prop_7_1 (hB : BidiscPowerSeries) (hG : GrunskyInequalityS)
    (h76i : Check_7_6_i) (h76ii : Check_7_6_ii) :
    ∀ f : ℂ → ℂ, InS f → ∀ θ : ℝ, deg 50.3 ≤ θ → θ ≤ deg 135 →
    0 < (Q f (zθ θ) (conj (zθ θ))).re :=
  prop_7_1_from_layer
    (fun f hf θ h0 hπ => by
      obtain ⟨h, hh⟩ := sec3_oddroot_exists f hf
      obtain ⟨γ, hγ, -⟩ := sec3_grunsky_exists hB h (sec3_oddroot_mem_S f h hf hh)
      exact ⟨O2 γ θ, (sec5_O2_contraction hG f h hf hh γ hγ θ h0 hπ).2.2.2, prop_5_1 f h hf hh γ hγ θ h0 hπ,
        prop_7_5_ii hB hG f h hf hh γ hγ θ h0 hπ⟩)
    h76i h76ii

/-! ## Section 8 (proof of the main theorems) -/

/-- Lemma 8.1: `θ₀ > 50.3°`, that is, `sin(503π/3600) < 17/40`. -/
theorem lem_8_1 : deg 50.3 < θ₀ ∧ Real.sin (503 * Real.pi / 3600) < 17 / 40 := Proofs.lem_8_1_proved

/-- Section 8: the three ranges `(0, θ₀]`, `[50.3°, 135°]` and `[135°, 180°]` cover `(0, π]`, and `180° = π`. -/
theorem sec8_cover :
    deg 180 = Real.pi ∧ ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi →
      θ ≤ θ₀ ∨ (deg 50.3 ≤ θ ∧ θ ≤ deg 135) ∨ (deg 135 ≤ θ ∧ θ ≤ deg 180) := Proofs.sec8_cover_proved

end Robinson.Paper
