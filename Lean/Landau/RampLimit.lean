module

public import Landau.Ramp

@[expose] public section

/-! Limits of smooth test pairings at two positive times. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem Mean.of_restrict {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {K : Set Ω} {c : ℝ} (h : Mean (μ.restrict K) c f)
    (hs : ∀ x, x ∉ K → f x = 0) : Mean μ c f := by
  have h₁ : Function.support f ⊆ K :=
    fun x hx => by_contra fun he => Function.mem_support.mp hx (hs x he)
  exact ⟨(integrableOn_iff_integrable_of_support_subset h₁).mp h.integrable,
    (setIntegral_eq_integral_of_forall_compl_eq_zero hs).symm.trans h.value⟩

namespace Ramp
variable {a b : ℝ} {F G : ℝ → ℝ} (n : ℕ)

theorem weight_mean (a : ℝ) : Mean volume 1 (deriv (step a n)) :=
  Mean.of_restrict (K := Icc a (a+scale n))
    ⟨((smooth n a).continuous_deriv (by simp)).continuousOn.integrableOn_compact isCompact_Icc,
      deriv_integral n a⟩ (fun _ hx => deriv_zero n hx)

theorem weight_integrable (ha : 0 < a) (hc : ContinuousOn F (Ici 0)) :
    Integrable (fun x => deriv (step a n) x * F x) := by
  have hs : Function.support (fun x => deriv (step a n) x * F x) ⊆ Icc a (a+scale n) := by
    refine fun x hx => by_contra fun he => Function.mem_support.mp hx ?_
    rw [deriv_zero n he,zero_mul]
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact (((smooth n a).continuous_deriv (by simp)).continuousOn.mul
    (hc.mono (show Icc a (a+scale n) ⊆ Ici (0:ℝ) from fun _ hx => ha.le.trans hx.1))).integrableOn_compact isCompact_Icc

theorem weight_limit (ha : 0 < a) (hc : ContinuousOn F (Ici 0)) :
    Tendsto (fun n => ∫ x, deriv (step a n) x * F x) atTop (𝓝 (F a)) := by
  have hf := hc.continuousAt (Ici_mem_nhds ha)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp hf (ε/2) (by positivity)
  filter_upwards [scale_tendsto.eventually (gt_mem_nhds hδ)] with n hn
  change scale n < δ at hn
  have hm := weight_mean n a
  have he : F a = ∫ x, deriv (step a n) x * F a := by
    rw [integral_mul_const,hm.value,one_mul]
  rw [dist_eq_norm]
  conv_lhs => rhs; rw [he]
  rw [← integral_sub (weight_integrable n ha hc) (hm.integrable.mul_const (F a))]
  have hb : ∀ x, ‖deriv (step a n) x * F x - deriv (step a n) x * F a‖ ≤
      deriv (step a n) x * (ε/2) := by
    intro x
    by_cases hx : x ∈ Icc a (a+scale n)
    · have h₀ : 0 ≤ deriv (step a n) x := (monotone n a).deriv_nonneg
      have hd : dist x a < δ := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith only [hx.2,hn]
      rw [← mul_sub,norm_mul,Real.norm_eq_abs (deriv _ _),abs_of_nonneg h₀]
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (hsmall hd).le) h₀
    · simp [deriv_zero n hx]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hm.integrable.mul_const (ε/2))
    (ae_of_all _ hb)) ?_
  rw [integral_mul_const,hm.value,one_mul]
  exact half_lt_self hε

theorem deriv_limit (ha : 0 < a) (hab : a ≤ b) (hc : ContinuousOn F (Ici 0)) :
    Tendsto (fun n => ∫ x, deriv (test a b n) x * F x) atTop (𝓝 (F a-F b)) := by
  have hb := ha.trans_le hab
  refine ((weight_limit ha hc).sub (weight_limit hb hc)).congr' (Eventually.of_forall fun n => ?_)
  simp only [test_deriv,sub_mul]
  exact (integral_sub (weight_integrable n ha hc) (weight_integrable n hb hc)).symm

theorem test_integrable (ha : 0 < a) (hab : a ≤ b) (hg : IntegrableOn G (Icc a (b+1))) :
    Integrable (fun x => test a b n x * G x) := by
  have hs : Function.support (fun x => test a b n x * G x) ⊆ Icc a (b+1) := by
    refine fun x hx => by_contra fun he => Function.mem_support.mp hx ?_
    rw [test_zero n hab he,zero_mul]
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (IntegrableOn.continuousOn_mul (test_valid n ha hab).smooth.continuous.continuousOn
      hg isCompact_Icc)

theorem source_limit (ha : 0 < a) (hab : a ≤ b) (hg : IntegrableOn G (Icc a (b+1))) :
    Tendsto (fun n => ∫ x, test a b n x * G x) atTop (𝓝 (∫ x in Icc a b, G x)) := by
  rw [integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Ioc]
  have hi := (integrable_indicator_iff measurableSet_Icc).mpr hg
  refine tendsto_integral_of_dominated_convergence (fun x => ‖(Icc a (b+1)).indicator G x‖)
    (fun n => (test_integrable n ha hab hg).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Icc a (b+1)
    · rw [indicator_of_mem hx,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (test_le n a b x)
    · rw [test_zero n hab hx,zero_mul,norm_zero]
      exact norm_nonneg _
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [test_stable hab x] with n hn
    rw [hn]
    by_cases hx : x ∈ Ioc a b <;> simp [hx]

end Ramp
end
end Landau.Velocity
