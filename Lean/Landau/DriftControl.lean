module

public import Landau.DriftQuadrature
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

@[expose] public section

/-! Mean-square convergence of the ordinary drift quadrature. Measurability
of the joint time/sample map follows from sections and continuity. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : ℝ → Ω → Space d} {T r C : ℝ} {π : ℕ → ℝ} {N : ℕ}

structure IncrementControl (P : Measure Ω) (F : ℝ → Ω → Space d) (C T : ℝ) : Prop where
  nonneg : 0 ≤ C
  increments : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    Integrable (fun w => r2 (F t w - F s w)) P ∧
    (∫ w, r2 (F t w - F s w) ∂P) ≤ C * (t-s)

theorem IncrementControl.block (h : IncrementControl P F C T)
    (hm : Measurable (Function.uncurry F)) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) (hr : t-s ≤ r) :
    Integrable (fun w => blockEnergy (fun u => F u w) s t) P ∧
      (∫ w, blockEnergy (fun u => F u w) s t ∂P) ≤ (t-s) * (C*r) := by
  let G := fun u w => r2 (F u w - F s w)
  have hg : Measurable (Function.uncurry G) :=
    smooth_r2.continuous.measurable.comp
      (hm.sub (hm.comp (measurable_const.prodMk measurable_snd)))
  have hb (u : ℝ) (hu : u ∈ Ioc s t) : Integrable (G u) P ∧
      (∫ w, G u w ∂P) ≤ C*r := by
    have hv := h.increments s u hs hu.1.le (hu.2.trans ht)
    exact ⟨hv.1,hv.2.trans (mul_le_mul_of_nonneg_left
      ((sub_le_sub hu.2 (le_refl s)).trans hr) h.nonneg)⟩
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Ioc s t)).prod P) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun u hu => (hb u hu).1,?_⟩
    have hnorm : StronglyMeasurable (fun u => ∫ w, ‖G u w‖ ∂P) :=
      hg.stronglyMeasurable.norm.integral_prod_right'
    refine (integrable_const (C*r)).mono' hnorm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hx (w) : ‖G u w‖ = G u w := (Real.norm_of_nonneg (r2_nonneg _))
    change ‖∫ w, ‖G u w‖ ∂P‖ ≤ _
    simp only [hx]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => r2_nonneg _)]
    exact (hb u hu).2
  simp only [blockEnergy,intervalIntegral.integral_of_le hst]
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ w, (∫ u in Ioc s t, G u w) ∂P) ≤ _
  rw [← integral_integral_swap hi]
  refine (integral_mono_ae hi.integral_prod_left (integrable_const (C*r))
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => (hb u hu).2)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hst),smul_eq_mul]

theorem IncrementControl.drift (h : IncrementControl P F C T)
    (hm : ∀ u, Measurable (F u)) (hc : ∀ w, Continuous (fun u => F u w))
    (hp : Partition π N T r) :
    Integrable (fun w => r2 (quadError (fun u => F u w) T π N)) P ∧
      (∫ w, r2 (quadError (fun u => F u w) T π N) ∂P) ≤ (1+T)^2 * (T*(C*r)) := by
  have ht : 0 ≤ T := hp.start ▸ hp.endpt ▸ hp.mono (Nat.zero_le N)
  have hj := measurable_uncurry_of_continuous_of_measurable (u := F) hc hm
  have hq : Measurable (fun w => quadError (fun u => F u w) T π N) := by
    simp only [quadError,intervalIntegral.integral_of_le ht]
    exact hj.stronglyMeasurable.integral_prod_left.measurable.sub
      (Finset.measurable_sum _ fun i _ =>
        (measurable_const (a := π (i+1)-π i)).smul (hm _))
  let Y i w := blockEnergy (fun u => F u w) (π i) (π (i+1))
  have hb (i) (hi : i ∈ Finset.range N) : Integrable (Y i) P ∧
      (∫ w, Y i w ∂P) ≤ (π (i+1)-π i) * (C*r) :=
    h.block hj (hp.inside (Finset.mem_range.mp hi).le).1 (hp.mono i.le_succ)
      (hp.inside (Finset.mem_range.mp hi)).2 (hp.size i (Finset.mem_range.mp hi))
  have hi := (integrable_finsetSum _ fun i h' => (hb i h').1).const_mul ((1+T)^2)
  have hz : Integrable (fun w => r2 (quadError (fun u => F u w) T π N)) P := by
    refine hi.mono' (smooth_r2.continuous.measurable.comp hq).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (r2_nonneg _)]
    exact hp.quad_bound (hc w)
  refine ⟨hz,(integral_mono hz hi (fun w => hp.quad_bound (hc w))).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ fun i h' => (hb i h').1]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i h' => (hb i h').2).trans_eq ?_)
    (sq_nonneg _)
  rw [← Finset.sum_mul,Finset.sum_range_sub,hp.start,hp.endpt,sub_zero]

end
end Landau.Velocity.Walk
