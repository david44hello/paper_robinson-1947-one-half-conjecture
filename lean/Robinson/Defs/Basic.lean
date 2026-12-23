/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Defs.Objects

/-!
# Further basic definitions

The Koebe function, the rotation and the dilation of Lemma 2.3, and the Koebe transform of Section 3.
-/

@[expose] public section

namespace Robinson

open Complex Metric

/-- The rotation `f_φ(z) = e^{-iφ} f(e^{iφ} z)` (Section 2). -/
noncomputable def rotate (φ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (-((φ : ℂ) * I)) * f (exp ((φ : ℂ) * I) * z)

/-- The dilation `F(u) = f(2ru) / (2r)` (Section 2). -/
noncomputable def dilate (r : ℝ) (f : ℂ → ℂ) (u : ℂ) : ℂ := f (2 * (r : ℂ) * u) / (2 * (r : ℂ))

/-- The Koebe transform `f_a(u) = (f((u + a)/(1 + ā u)) - f(a)) / ((1 - |a|²) f'(a))` (Section 3). -/
noncomputable def koebeTransform (f : ℂ → ℂ) (a : ℂ) (u : ℂ) : ℂ :=
  (f ((u + a) / (1 + (starRingEnd ℂ) a * u)) - f a) / (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv f a)

end Robinson
