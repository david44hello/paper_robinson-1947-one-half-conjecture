module

public import Mathlib

/-!
# The derivative of an injective holomorphic function has no zero

Five lemmas of `lean/OAI/Analysis/StrictMeans/DiskAutomorphisms.lean` of https://github.com/openai/math, commit
25d68c071b4859f800ddbe07a3d51f37830104d2, licensed under the Apache License 2.0. The lines of the
module system, the imports and this comment are new.
-/

namespace OAI

open Set Filter Metric Complex Function
open scoped Topology

namespace StrictInverseFirstPower

@[expose] public noncomputable section

lemma not_eventually_constant_of_injOn {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hs : s ∈ 𝓝 z) (hi : InjOn f s) :
    ¬ ∀ᶠ w in 𝓝 z, f w = f z := by
  intro h
  have hz := mem_of_mem_nhds hs
  have hh : ∀ᶠ w in 𝓝[≠] z, False := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hs,
      eventually_mem_nhdsWithin] with w hw hws hwz
    exact hwz (hi hws hz hw)
  exact Filter.Eventually.exists hh |>.elim (fun _ h => h)

lemma analytic_injOn_map_nhds {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hs : s ∈ 𝓝 z) (hi : InjOn f s) (hf : AnalyticAt ℂ f z) :
    map f (𝓝 z) = 𝓝 (f z) := by
  exact le_antisymm hf.continuousAt
    (hf.eventually_constant_or_nhds_le_map_nhds.resolve_left
      (not_eventually_constant_of_injOn hs hi))

lemma invFunOn_continuousAt {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hs : s ∈ 𝓝 z) (hi : InjOn f s) (hf : AnalyticAt ℂ f z) :
    ContinuousAt (invFunOn f s) (f z) := by
  have hz := mem_of_mem_nhds hs
  rw [ContinuousAt, hi.leftInvOn_invFunOn hz, ← analytic_injOn_map_nhds hs hi hf]
  change map (invFunOn f s) (map f (𝓝 z)) ≤ 𝓝 z
  rw [Filter.map_map]
  have hh : (invFunOn f s ∘ f) =ᶠ[𝓝 z] id := by
    filter_upwards [hs] with w hw
    exact hi.leftInvOn_invFunOn hw
  exact (tendsto_congr' hh).mpr tendsto_id

lemma deriv_eventually_ne_zero_of_injOn {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hs : IsOpen s) (hz : z ∈ s) (hi : InjOn f s) (hf : DifferentiableOn ℂ f s) :
    ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0 := by
  have hfa : AnalyticAt ℂ (deriv f) z := (hf.deriv hs).analyticAt (hs.mem_nhds hz)
  refine hfa.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro hzero
  have he : ∀ᶠ w in 𝓝 z, w ∈ s ∧ deriv f w = 0 :=
    Filter.Eventually.and (hs.mem_nhds hz) hzero
  obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff.mp he
  have hdiff : DifferentiableOn ℂ f (ball z r) := hf.mono (fun w hw => (hrsub hw).1)
  have hc : ∀ᶠ w in 𝓝 z, f w = f z := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected hdiff
      (fun w hw => (hrsub hw).2) hw (mem_ball_self hr)
  exact not_eventually_constant_of_injOn (hs.mem_nhds hz) hi hc

theorem deriv_ne_zero_of_injOn {s : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hs : IsOpen s) (hz : z ∈ s) (hi : InjOn f s) (hf : DifferentiableOn ℂ f s) :
    deriv f z ≠ 0 := by
  let g := invFunOn f s
  have hfa : AnalyticAt ℂ f z := hf.analyticAt (hs.mem_nhds hz)
  have hg : ContinuousAt g (f z) := invFunOn_continuousAt (hs.mem_nhds hz) hi hfa
  have hgz : g (f z) = z := hi.leftInvOn_invFunOn hz
  have himage : f '' s ∈ 𝓝 (f z) := by
    rw [← analytic_injOn_map_nhds (hs.mem_nhds hz) hi hfa]
    exact image_mem_map (hs.mem_nhds hz)
  have hder := deriv_eventually_ne_zero_of_injOn hs hz hi hf
  have hder' : ∀ᶠ w in 𝓝 (f z), g w ≠ z → deriv f (g w) ≠ 0 := by
    have hh := hg.tendsto
    rw [hgz] at hh
    exact hh.eventually (eventually_nhdsWithin_iff.mp hder)
  have hgd : ∀ᶠ w in 𝓝[≠] (f z), DifferentiableAt ℂ g w := by
    filter_upwards [hder'.filter_mono nhdsWithin_le_nhds,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds himage, eventually_mem_nhdsWithin]
      with w hd hw hwz
    have hgw : g w ∈ s := invFunOn_mem hw
    have hfg : f (g w) = w := invFunOn_eq hw
    have hgne : g w ≠ z := by
      intro he
      apply hwz
      change w = f z
      rw [← hfg, he]
    have hleft : ∀ᶠ x in 𝓝 (g w), g (f x) = x := by
      filter_upwards [hs.mem_nhds hgw] with x hx
      exact hi.leftInvOn_invFunOn hx
    have hh := (hf.analyticAt (hs.mem_nhds hgw)).hasStrictDerivAt.to_local_left_inverse
      (hd hgne) hleft
    simpa only [hfg] using hh.hasDerivAt.differentiableAt
  have hga := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hgd hg
  have hcomp := hga.differentiableAt.hasDerivAt.comp z (hf.differentiableAt (hs.mem_nhds hz)).hasDerivAt
  have hleft : (g ∘ f) =ᶠ[𝓝 z] id := by
    filter_upwards [hs.mem_nhds hz] with x hx
    exact hi.leftInvOn_invFunOn hx
  have hid : HasDerivAt (g ∘ f) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq hleft
  have he := hcomp.unique hid
  intro hzero
  simp only [hzero, mul_zero] at he
  exact zero_ne_one he

end

end StrictInverseFirstPower

end OAI
