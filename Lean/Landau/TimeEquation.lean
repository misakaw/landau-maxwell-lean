module

public import Landau.RampLimit

@[expose] public section

/-! Recovery of a time balance and a classical derivative from distributions. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Ramp
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {F G : ℝ → ℝ} {η : ℝ → ℝ} {a b t : ℝ}

theorem TimeTest.zero_outside (h : TimeTest η) (ht : t ∉ Ici (0:ℝ)) :
    weakIntegrand F G η t = 0 := by
  have hn : t ∉ tsupport η := fun hx => ht (mem_Ici.mpr (mem_Ioi.mp (h.positive hx)).le)
  have h₁ : η t = 0 := by_contra fun hc => hn (subset_tsupport _ (Function.mem_support.mpr hc))
  have h₂ : deriv η t = 0 := by_contra fun hc =>
    hn (tsupport_deriv_subset (subset_tsupport _ (Function.mem_support.mpr hc)))
  simp only [weakIntegrand,h₁,h₂,zero_mul,add_zero]

namespace TimeEquation
variable (h : TimeEquation F G) (hc : ContinuousOn F (Ici 0))
include h hc

/-- Local integrability of the second pairing is a consequence of the test identity. -/
theorem integrable (ha : 0 < a) (hab : a ≤ b) : IntegrableOn G (Icc a b) := by
  obtain ⟨n,hn⟩ := (scale_tendsto.eventually (gt_mem_nhds (half_pos ha))).exists
  change scale n < a/2 at hn
  have ht := test_valid n (half_pos ha) (show a/2 ≤ b by linarith)
  have hs : Icc a b ⊆ Ici (0:ℝ) := fun _ hx => ha.le.trans hx.1
  have hi : IntegrableOn (weakIntegrand F G (test (a/2) b n)) (Icc a b) :=
    IntegrableOn.mono_set (h _ ht).integrable hs
  have hj := ((ht.smooth.continuous_deriv (by simp)).continuousOn.mul
    (hc.mono hs)).integrableOn_compact (μ := volume) isCompact_Icc
  refine (hi.sub hj).congr_fun ?_ measurableSet_Icc
  intro x hx
  have hx' : test (a/2) b n x = 1 := by
    rw [test,right n (by linarith [hx.1] : a/2 + scale n ≤ x),left n hx.2,sub_zero]
  simp [weakIntegrand,hx']

theorem integral_test (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    (∫ x, deriv (test a b n) x * F x) + (∫ x, test a b n x * G x) = 0 := by
  have ht := test_valid n ha hab
  have h₀ := (h _ ht).of_restrict fun _ hx => ht.zero_outside hx
  have hi := test_integrable n ha hab (h.integrable hc ha (show a ≤ b+1 by linarith))
  have hj : Integrable (fun x => deriv (test a b n) x * F x) := by
    simp only [test_deriv,sub_mul]
    exact (weight_integrable n ha hc).sub (weight_integrable n (ha.trans_le hab) hc)
  rw [← integral_add hj hi]
  exact h₀.value

theorem balance (ha : 0 < a) (hab : a ≤ b) : F b - F a = ∫ t in Icc a b, G t := by
  have hd := deriv_limit ha hab hc
  have hs := source_limit ha hab (h.integrable hc ha (show a ≤ b+1 by linarith))
  have hz : F a - F b + (∫ t in Icc a b, G t) = 0 :=
    tendsto_nhds_unique (hd.add hs) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (h.integral_test hc ha hab n).symm))
  linarith

theorem constant (hg : ∀ t, 0 < t → G t = 0) (ht : 0 ≤ t) : F t = F 0 := by
  rcases ht.eq_or_lt with he|he
  · rw [he]
  have hh : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (hc 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hh
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)] with x hx hxt
  have h₀ := h.balance hc (show 0 < x from hx) (le_of_lt hxt)
  have h₁ : (∫ y in Icc x t, G y) = ∫ _ in Icc x t, (0:ℝ) :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun y hy => hg y
      (lt_of_lt_of_le hx hy.1))
  rw [h₁,integral_zero] at h₀
  exact sub_eq_zero.mp h₀

theorem classical (hg : ContinuousOn G (Ioi 0)) (ht : 0 < t) :
    HasDerivAt F (G t) t := by
  have ht' := half_lt_self ht
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht'.le).mpr
    (h.integrable hc (half_pos ht) ht'.le)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hg.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hg.continuousAt (Ioi_mem_nhds ht))
  apply (hd.add_const (F (t/2))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht'] with x hx
  have hx' : t/2 ≤ x := le_of_lt hx
  rw [intervalIntegral.integral_of_le hx',← integral_Icc_eq_integral_Ioc,
    ← h.balance hc (half_pos ht) hx',sub_add_cancel]

end TimeEquation
end
end Landau.Velocity
