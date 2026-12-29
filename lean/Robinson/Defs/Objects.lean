/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.CellNumbers
public import Robinson.Defs.Exterior

/-!
# The objects of Sections 3, 5 and 7

The ball `𝓑` of symmetric contractions, functions that are holomorphic near it, the Grunsky coefficients and
the Grunsky matrix, the odd square root, and the compression `O₂`. The proofs use them, the statements of
the six compared theorems do not.
-/

@[expose] public section

namespace Robinson

open Complex Metric Matrix
open ComplexConjugate

/-- The point `s = 2^{-1/2} e^{iθ/4}` (Section 5), so that `s² = z_θ`. -/
noncomputable def sθ (θ : ℝ) : ℂ := ((Real.sqrt 2)⁻¹ : ℝ) * exp (((θ / 4 : ℝ) : ℂ) * I)

/-- The operator norm `‖M‖` of `M` on `ℂ²` with the Euclidean norm. -/
noncomputable def opNorm (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖

/-- `M` lies in the ball `𝓑 = {M ∈ ℂ^{2×2} : M = Mᵀ, ‖M‖ ≤ 1}` (Section 5). -/
def InBall (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop := Mᵀ = M ∧ opNorm M ≤ 1

/-- The entrywise complex conjugate `M̄` (Section 5). -/
def mconj (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := M.map conj

/-- `M` is symmetric and unitary (Section 5). -/
def IsSymmUnitary (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop := Mᵀ = M ∧ M * Mᴴ = 1

/-- The symmetric matrix `[[a, b], [b, d]]` with the entries `p = (a, b, d) ∈ ℂ³` (Section 5). -/
def symMat (p : ℂ × ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![p.1, p.2.1; p.2.1, p.2.2]

/-- `Φ` is holomorphic on a neighbourhood of `𝓑` in the space `ℂ³` of symmetric complex `2 × 2` matrices (Proposition
5.2). -/
def HolomorphicNearBall (Φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ) : Prop :=
  ∃ U : Set (ℂ × ℂ × ℂ), IsOpen U ∧ {p | InBall (symMat p)} ⊆ U ∧ DifferentiableOn ℂ (fun p => Φ (symMat p)) U

/-- The quotient `((g(s) - g(t))/(s - t)) · (s/g(s)) · (t/g(t))`, whose logarithm is the Grunsky
kernel of `g` (Section 3). The first factor is `g'(s)` when `s = t`, the second is `1` when `s = 0`,
and the third is `1` when `t = 0`. -/
noncomputable def kernelQuot (g : ℂ → ℂ) (s t : ℂ) : ℂ :=
  (if s = t then deriv g s else (g s - g t) / (s - t)) * (if s = 0 then 1 else s / g s) *
    (if t = 0 then 1 else t / g t)

/-- The sum `∑ γ_{nm} sⁿ tᵐ` over all pairs `(n, m)` of natural numbers (Section 3). -/
noncomputable def kser (γ : ℕ → ℕ → ℂ) (s t : ℂ) : ℂ :=
  ∑' nm : ℕ × ℕ, γ nm.1 nm.2 * s ^ nm.1 * t ^ nm.2

/-- The numbers `γ_{nm}` are the Grunsky coefficients of `g` (Section 3): `γ_{nm} = 0` when `n = 0`
or `m = 0`, and for all `s, t ∈ 𝔻` the double series `∑ γ_{nm} sⁿ tᵐ` converges absolutely and the
exponential of its sum is `kernelQuot g s t`. The sum is then the Grunsky kernel `K_g(s, t)`,
because it is continuous on `𝔻 × 𝔻` and vanishes at the origin. -/
def IsGrunskyCoeff (g : ℂ → ℂ) (γ : ℕ → ℕ → ℂ) : Prop :=
  (∀ n m : ℕ, n = 0 ∨ m = 0 → γ n m = 0) ∧
    ∀ s t : ℂ, s ∈ ball (0 : ℂ) 1 → t ∈ ball (0 : ℂ) 1 →
      Summable (fun nm : ℕ × ℕ => ‖γ nm.1 nm.2 * s ^ nm.1 * t ^ nm.2‖) ∧
        exp (kser γ s t) = kernelQuot g s t

/-- The bilinear form `xᵀ A y = ∑ₙ xₙ ∑ₘ Aₙₘ yₘ` on sequences (Section 3), without complex
conjugation, as an iterated sum. -/
noncomputable def bilinf (x : ℕ → ℂ) (A : ℕ → ℕ → ℂ) (y : ℕ → ℂ) : ℂ :=
  ∑' n : ℕ, x n * ∑' m : ℕ, A n m * y m

/-- `h` is the odd square root of `f` (Section 3): `h` is holomorphic on `𝔻` and odd,
`h(s)² = f(s²)` for `s ∈ 𝔻`, and `h'(0) = 1`. -/
def IsOddRoot (f h : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ h (ball 0 1) ∧ (∀ s ∈ ball (0 : ℂ) 1, h (-s) = -h s) ∧
    (∀ s ∈ ball (0 : ℂ) 1, h s ^ 2 = f (s ^ 2)) ∧ deriv h 0 = 1

/-- The vector `a(s)` with the entries `sⁿ/√n` at the odd `n` (Section 3), and `0` at the even
`n`. -/
noncomputable def aOdd (s : ℂ) (n : ℕ) : ℂ := if n % 2 = 1 then s ^ n / (Real.sqrt n : ℂ) else 0

/-- The vector `a_e(s)` with the entries `sⁿ/√n` at the even `n ≥ 2` (Section 3), and `0` at the
other `n`. -/
noncomputable def aEven (s : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 ∧ n ≠ 0 then s ^ n / (Real.sqrt n : ℂ) else 0

/-- The vector `b_e(s)` with the entries `√n sⁿ` at the even `n ≥ 2` (Section 7), and `0` at the
other `n`. -/
noncomputable def bEven (s : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 ∧ n ≠ 0 then (Real.sqrt n : ℂ) * s ^ n else 0

/-- The block `O` of the Grunsky matrix (Section 3): the entries whose two indices are odd, and `0`
elsewhere. -/
noncomputable def Oblock (γ : ℕ → ℕ → ℂ) (n m : ℕ) : ℂ :=
  if n % 2 = 1 ∧ m % 2 = 1 then Cmat γ n m else 0

/-- The block `E` of the Grunsky matrix (Section 3): the entries whose two indices are even and at
least `2`, and `0` elsewhere. -/
noncomputable def Eblock (γ : ℕ → ℕ → ℂ) (n m : ℕ) : ℂ :=
  if n % 2 = 0 ∧ n ≠ 0 ∧ m % 2 = 0 ∧ m ≠ 0 then Cmat γ n m else 0

/-- The real vector `u = Re a(s)` at `s = 2^{-1/2} e^{iθ/4}` (Section 5). -/
noncomputable def uvec (θ : ℝ) (n : ℕ) : ℝ := (aOdd (sθ θ) n).re

/-- The real vector `v = Im a(s)` at `s = 2^{-1/2} e^{iθ/4}` (Section 5). -/
noncomputable def vvec (θ : ℝ) (n : ℕ) : ℝ := (aOdd (sθ θ) n).im

/-- The two columns `u/l₁₁` and `(v - l₂₁ u/l₁₁)/l₂₂` of the matrix `V`, which the Gram-Schmidt
process gives from `u` and `v` (Section 5). -/
noncomputable def Vcol (θ : ℝ) (j : Fin 2) (n : ℕ) : ℝ :=
  if j = 0 then uvec θ n / l11 θ else (vvec θ n - l21 θ * (uvec θ n / l11 θ)) / l22 θ

/-- The `2 × 2` matrix `O₂ = Vᵀ O V` (Section 5). In the paper `O` is the odd block of the Grunsky
matrix of the odd square root `h` of `f`, so `γ` stands for the Grunsky coefficients of `h`. -/
noncomputable def O2 (γ : ℕ → ℕ → ℂ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => bilinf (fun n => (Vcol θ i n : ℂ)) (Oblock γ) (fun n => (Vcol θ j n : ℂ))

end Robinson
