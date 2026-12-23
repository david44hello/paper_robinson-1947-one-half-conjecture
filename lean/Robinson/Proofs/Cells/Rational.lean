/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Robinson.Proofs.Cells.Formulas

/-!
# Lemma 4.8: the number `η⁺`, and the way from `ℚ` to `ℝ`
-/

@[expose] public section

namespace Robinson.Cells

/-- The maximum of `ρ (1 - ρ)` on a cell is attained at one of its ends. -/
theorem etaPlus_eq (i : ℕ) (hi : i < 256) :
    etaPlus ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) = etaC ((i : ℝ) / 256) (((i : ℝ) + 1) / 256) := by
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  suffices h : sSup ((fun ρ : ℝ => ρ * (1 - ρ)) '' Set.Icc ((i : ℝ) / 256) (((i : ℝ) + 1) / 256)) =
      max ((i : ℝ) / 256 * (1 - (i : ℝ) / 256)) (((i : ℝ) + 1) / 256 * (1 - ((i : ℝ) + 1) / 256)) by
    unfold etaPlus etaC
    rw [h]
  have hle : (i : ℝ) / 256 ≤ ((i : ℝ) + 1) / 256 := by linarith
  rcases Nat.lt_or_ge i 128 with hi' | hi'
  · have h1 : (i : ℝ) + 1 ≤ 128 := by exact_mod_cast hi'
    rw [max_eq_right (by nlinarith)]
    refine IsGreatest.csSup_eq ⟨⟨_, Set.right_mem_Icc.2 hle, rfl⟩, ?_⟩
    rintro _ ⟨ρ, ⟨h2, h3⟩, rfl⟩
    have h4 : 0 ≤ 1 - ((i : ℝ) + 1) / 256 - ρ := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h3) h4]
  · have h1 : (128 : ℝ) ≤ i := by exact_mod_cast hi'
    rw [max_eq_left (by nlinarith)]
    refine IsGreatest.csSup_eq ⟨⟨_, Set.left_mem_Icc.2 hle, rfl⟩, ?_⟩
    rintro _ ⟨ρ, ⟨h2, h3⟩, rfl⟩
    have h4 : 0 ≤ ρ + (i : ℝ) / 256 - 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h4]

/-- `ν⁺` of a rational cell. -/
theorem nuC_cast (lo : ℚ) : ((nuC lo : ℚ) : ℝ) = nuC (lo : ℝ) := by
  unfold nuC
  push_cast
  rfl

/-- `η⁺` of a rational cell. -/
theorem etaC_cast (lo hi : ℚ) : ((etaC lo hi : ℚ) : ℝ) = etaC (lo : ℝ) (hi : ℝ) := by
  unfold etaC
  push_cast
  rfl

/-! The functions of `Formulas.lean` have the same values in `ℚ` and in `ℝ`. -/

private theorem yv_cast :
    ((yv : ℚ) : ℝ) = yv := by
  unfold yv
  push_cast
  rfl

private theorem nP_cast (x : ℚ) :
    ((nP x : ℚ) : ℝ) = nP (x : ℝ) := by
  unfold nP
  push_cast
  rfl

private theorem b1_cast (x : ℚ) :
    ((b1 x : ℚ) : ℝ) = b1 (x : ℝ) := by
  unfold b1
  push_cast
  rfl

private theorem b1d_cast (x : ℚ) :
    ((b1d x : ℚ) : ℝ) = b1d (x : ℝ) := by
  unfold b1d
  push_cast
  rfl

private theorem b2_cast (x : ℚ) :
    ((b2 x : ℚ) : ℝ) = b2 (x : ℝ) := by
  unfold b2
  push_cast
  rfl

private theorem b2d_cast (x : ℚ) :
    ((b2d x : ℚ) : ℝ) = b2d (x : ℝ) := by
  unfold b2d
  push_cast
  rfl

private theorem gg_cast (x : ℚ) :
    ((gg x : ℚ) : ℝ) = gg (x : ℝ) := by
  unfold gg
  push_cast [nP_cast, b2_cast]
  rfl

private theorem ggd_cast (x : ℚ) :
    ((ggd x : ℚ) : ℝ) = ggd (x : ℝ) := by
  unfold ggd
  push_cast [nP_cast, b2_cast, b2d_cast]
  rfl

private theorem z6_cast (ν x : ℚ) :
    ((z6 ν x : ℚ) : ℝ) = z6 (ν : ℝ) (x : ℝ) := by
  unfold z6
  push_cast
  rfl

private theorem z6d_cast (ν x : ℚ) :
    ((z6d ν x : ℚ) : ℝ) = z6d (ν : ℝ) (x : ℝ) := by
  unfold z6d
  push_cast
  rfl

private theorem k1_cast (a w : ℚ) :
    ((k1 a w : ℚ) : ℝ) = k1 (a : ℝ) (w : ℝ) := by
  unfold k1
  push_cast
  rfl

private theorem k2_cast (a w : ℚ) :
    ((k2 a w : ℚ) : ℝ) = k2 (a : ℝ) (w : ℝ) := by
  unfold k2
  push_cast
  rfl

private theorem k2d_cast (ν a w d : ℚ) :
    ((k2d ν a w d : ℚ) : ℝ) = k2d (ν : ℝ) (a : ℝ) (w : ℝ) (d : ℝ) := by
  unfold k2d
  push_cast
  rfl

private theorem ww_cast (ν s x : ℚ) :
    ((ww ν s x : ℚ) : ℝ) = ww (ν : ℝ) (s : ℝ) (x : ℝ) := by
  unfold ww
  push_cast [b1_cast]
  rfl

private theorem hC_cast (p m : ℚ) :
    ((hC p m : ℚ) : ℝ) = hC (p : ℝ) (m : ℝ) := by
  unfold hC
  push_cast [yv_cast]
  rfl

private theorem wC_cast (p m dp dm : ℚ) :
    ((wC p m dp dm : ℚ) : ℝ) = wC (p : ℝ) (m : ℝ) (dp : ℝ) (dm : ℝ) := by
  unfold wC
  push_cast [yv_cast]
  rfl

private theorem vV_cast (ν : ℚ) :
    ((vV ν : ℚ) : ℝ) = vV (ν : ℝ) := by
  unfold vV
  push_cast
  rfl

private theorem tT_cast (ν : ℚ) :
    ((tT ν : ℚ) : ℝ) = tT (ν : ℝ) := by
  unfold tT
  push_cast [yv_cast, vV_cast]
  rfl

private theorem h1U_cast (ν s : ℚ) :
    ((h1U ν s : ℚ) : ℝ) = h1U (ν : ℝ) (s : ℝ) := by
  unfold h1U
  push_cast [yv_cast, nP_cast, b1_cast, k1_cast, ww_cast]
  rfl

private theorem pU_cast (ν s : ℚ) :
    ((pU ν s : ℚ) : ℝ) = pU (ν : ℝ) (s : ℝ) := by
  unfold pU
  push_cast [yv_cast, gg_cast, k2_cast, ww_cast]
  rfl

private theorem mU_cast (ν s : ℚ) :
    ((mU ν s : ℚ) : ℝ) = mU (ν : ℝ) (s : ℝ) := by
  unfold mU
  push_cast [yv_cast, gg_cast, k2_cast, ww_cast]
  rfl

private theorem h2U_cast (ν s : ℚ) :
    ((h2U ν s : ℚ) : ℝ) = h2U (ν : ℝ) (s : ℝ) := by
  unfold h2U
  push_cast [yv_cast, pU_cast, mU_cast]
  rfl

private theorem dpU_cast (ν s : ℚ) :
    ((dpU ν s : ℚ) : ℝ) = dpU (ν : ℝ) (s : ℝ) := by
  unfold dpU
  push_cast [yv_cast, b1d_cast, gg_cast, ggd_cast, k2_cast, k2d_cast, ww_cast]
  rfl

private theorem dmU_cast (ν r s : ℚ) :
    ((dmU ν r s : ℚ) : ℝ) = dmU (ν : ℝ) (r : ℝ) (s : ℝ) := by
  unfold dmU
  push_cast [yv_cast, b1d_cast, gg_cast, ggd_cast, k2_cast, k2d_cast, ww_cast]
  rfl

private theorem w2U_cast (ν r s : ℚ) :
    ((w2U ν r s : ℚ) : ℝ) = w2U (ν : ℝ) (r : ℝ) (s : ℝ) := by
  unfold w2U
  push_cast [yv_cast, pU_cast, mU_cast, dpU_cast, dmU_cast]
  rfl

private theorem pH_cast (ν : ℚ) :
    ((pH ν : ℚ) : ℝ) = pH (ν : ℝ) := by
  unfold pH
  push_cast [yv_cast]
  rfl

private theorem n6_cast (ν : ℚ) :
    ((n6 ν : ℚ) : ℝ) = n6 (ν : ℝ) := by
  unfold n6
  push_cast [yv_cast, z6_cast, z6d_cast, hC_cast, wC_cast, tT_cast, pH_cast]
  rfl

private theorem piL_cast (ν s : ℚ) :
    ((piL ν s : ℚ) : ℝ) = piL (ν : ℝ) (s : ℝ) := by
  unfold piL
  push_cast [h1U_cast, pH_cast]
  rfl

private theorem numU_cast (ν r s n : ℚ) :
    ((numU ν r s n : ℚ) : ℝ) = numU (ν : ℝ) (r : ℝ) (s : ℝ) (n : ℝ) := by
  unfold numU
  push_cast [tT_cast, h1U_cast, h2U_cast, w2U_cast]
  rfl

private theorem dL_cast (lo hi ν r s n : ℚ) :
    ((dL lo hi ν r s n : ℚ) : ℝ) = dL (lo : ℝ) (hi : ℝ) (ν : ℝ) (r : ℝ) (s : ℝ) (n : ℝ) := by
  unfold dL
  push_cast [yv_cast, piL_cast, numU_cast]
  rfl

private theorem qA_cast (hi d : ℚ) :
    ((qA hi d : ℚ) : ℝ) = qA (hi : ℝ) (d : ℝ) := by
  unfold qA
  push_cast
  rfl

private theorem qB_cast (hi ν d : ℚ) :
    ((qB hi ν d : ℚ) : ℝ) = qB (hi : ℝ) (ν : ℝ) (d : ℝ) := by
  unfold qB
  push_cast [n6_cast]
  rfl

/-- The inequalities between rational numbers hold for the same numbers in `ℝ`. -/
theorem good_cast (lo hi ν η r s n : ℚ) (h : Good lo hi ν η r s n) :
    Good (lo : ℝ) (hi : ℝ) (ν : ℝ) (η : ℝ) (r : ℝ) (s : ℝ) (n : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have e1 : ((-yv : ℚ) : ℝ) = -yv := by rw [Rat.cast_neg, yv_cast]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4
  · have h := Rat.cast_pos (K := ℝ) |>.2 h5
    rwa [ww_cast, yv_cast] at h
  · have h := Rat.cast_pos (K := ℝ) |>.2 h6
    rwa [ww_cast, e1] at h
  · have h := Rat.cast_nonneg (K := ℝ) |>.2 h7
    rwa [Rat.cast_add, Rat.cast_mul, b1d_cast, e1] at h
  · exact_mod_cast h8
  · have h := Rat.cast_le (K := ℝ) |>.2 h9
    push_cast [n6_cast] at h
    exact h
  · have h := Rat.cast_nonneg (K := ℝ) |>.2 h10
    rwa [numU_cast] at h
  · have h := Rat.cast_nonneg (K := ℝ) |>.2 h11
    rwa [h1U_cast] at h
  · have h := Rat.cast_pos (K := ℝ) |>.2 h12
    rwa [piL_cast] at h
  · have h := Rat.cast_pos (K := ℝ) |>.2 h13
    rwa [dL_cast] at h
  · refine h14.imp (fun h => ⟨?_, ?_⟩) (fun h => ⟨?_, ?_⟩)
    · have h' := Rat.cast_nonneg (K := ℝ) |>.2 h.1
      rwa [qA_cast, dL_cast] at h'
    · have h' := Rat.cast_nonneg (K := ℝ) |>.2 h.2
      rwa [qB_cast, dL_cast] at h'
    · have h' := Rat.cast_pos (K := ℝ) |>.2 h.1
      rwa [qA_cast, dL_cast] at h'
    · have h' := Rat.cast_lt (K := ℝ) |>.2 h.2
      push_cast [qA_cast, qB_cast, dL_cast] at h'
      exact h'

end Robinson.Cells
