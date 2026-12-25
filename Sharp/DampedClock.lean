module
public import Sharp.FisherClock

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

def dampedGap (d : ℕ) (t : ℝ) : ℝ :=
  fisherClock d t / thermalFactor d t -
    ((d:ℝ)/order d) * (Real.exp (2*t)-1)^2

theorem dampedGap_zero (d : ℕ) : dampedGap d 0 = 0 := by
  simp [dampedGap, fisherClock_zero]

theorem dampedGap_hasDerivAt {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (dampedGap d)
      (4*((d:ℝ)/order d)*scale t *
        (1 / thermalFactor d t - (Real.exp (2*t))^2)) t := by
  have hq : order d ≠ 0 := ne_of_gt (order_pos hd)
  have hRpos := thermalFactor_pos d t
  have hR : HasDerivAt (fun s : ℝ => thermalFactor d s)
      (-(relaxationRate d)*thermalFactor d t) t := by
    have hinner : HasDerivAt (fun s : ℝ => -(relaxationRate d)*s)
        (-(relaxationRate d)) t := by
      convert (hasDerivAt_const t (-(relaxationRate d))).mul (hasDerivAt_id t) using 1
      · ext s; simp
      · simp
    simpa [thermalFactor, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (-(relaxationRate d)*t)).comp t hinner
  have hinnerE : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
    convert (hasDerivAt_const t 2).mul (hasDerivAt_id t) using 1
    · ext s; simp
    · simp
  have hE : HasDerivAt (fun s : ℝ => Real.exp (2*s))
      (2*Real.exp (2*t)) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (2*t)).comp t hinnerE
  have hclock := fisherClock_hasDerivAt hd t
  have hquot := hclock.div hR hRpos.ne'
  have hsq := (hE.sub (hasDerivAt_const t 1)).pow 2
  have hg := hquot.sub (hsq.const_mul ((d:ℝ)/order d))
  unfold dampedGap
  have hEid : Real.exp (2*t)-1 = Real.exp (2*t)*scale t := by
    unfold scale
    rw [mul_sub,mul_one,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]
  have hq0 := order_pos hd
  have ho : 0 < 1 + 2/order d := by positivity
  have hh : 1 + (2*((d:ℝ)/order d)-1)*fisherClock d t - thermalFactor d t =
      2*((d:ℝ)/order d)*scale t := by
    unfold fisherClock scale
    field_simp
    unfold order
    ring
  apply hg.congr_deriv
  change (2*((1-thermalFactor d t)-fisherClock d t)*thermalFactor d t -
    fisherClock d t * (-(relaxationRate d)*thermalFactor d t))/(thermalFactor d t)^2 -
    (d:ℝ)/order d * (↑(2:ℕ) * (Real.exp (2*t)-1)^(2-1) * (2*Real.exp (2*t)-0)) = _
  rw [hEid,relaxationRate,show 4*(d:ℝ)/order d = 4*((d:ℝ)/order d) by ring]
  norm_num
  have heq : 2*((1-thermalFactor d t)-fisherClock d t)*thermalFactor d t -
      fisherClock d t * (-(4*((d:ℝ)/order d))*thermalFactor d t) =
      4*((d:ℝ)/order d)*scale t*thermalFactor d t := by
    linear_combination 2 * thermalFactor d t * hh
  norm_num at heq
  rw [heq]
  field_simp
  ring

theorem clock_inverse_bound {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 / thermalFactor d t - (Real.exp (2*t))^2 := by
  have hrate := relaxationRate_ge_four hd
  have he : 4*t ≤ relaxationRate d*t := by nlinarith
  have hexp : Real.exp (4*t) ≤ Real.exp (relaxationRate d*t) := Real.exp_le_exp.mpr he
  have hrel : Real.exp (relaxationRate d*t) = (thermalFactor d t)⁻¹ := by
    unfold thermalFactor
    rw [← Real.exp_neg]
    congr 1
    ring
  have hpow : (Real.exp (2*t))^2 = Real.exp (4*t) := by
    rw [show 4*t = (2*t)+(2*t) by ring, Real.exp_add]
    ring
  rw [← hpow, hrel] at hexp
  exact sub_nonneg.mpr (by simpa [one_div] using hexp)

theorem damped_clock {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    ((d:ℝ)/order d) * (thermalFactor d t * Real.exp (2*t)^2) * (scale t)^2 ≤
      fisherClock d t := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn : 0 < (d:ℝ)/order d := div_pos (by positivity) (order_pos hd)
  have hRpos := thermalFactor_pos d t
  have hRC : Continuous (thermalFactor d) := by
    unfold thermalFactor relaxationRate
    fun_prop
  have hRne : ∀ s, thermalFactor d s ≠ 0 := fun s => (thermalFactor_pos d s).ne'
  have hFC : Continuous (fisherClock d) := (fisherClock_contDiff d).continuous
  have hExpC : Continuous (fun s : ℝ => Real.exp (2*s)) := by fun_prop
  have hGapC : Continuous (dampedGap d) := by
    unfold dampedGap
    exact (hFC.div hRC hRne).sub
      (continuous_const.mul ((hExpC.sub continuous_const).pow 2))
  have hcont : ContinuousOn (dampedGap d) (Icc 0 t) := hGapC.continuousOn
  have hInvC : Continuous (fun s : ℝ => 1 / thermalFactor d s) := by
    exact continuous_const.div hRC hRne
  have hScaleC : Continuous scale := by unfold scale; fun_prop
  have hderivCont : Continuous (fun s : ℝ =>
      4*((d:ℝ)/order d)*scale s *
        (1 / thermalFactor d s - (Real.exp (2*s))^2)) := by
    exact (continuous_const.mul hScaleC).mul (hInvC.sub (hExpC.pow 2))
  have hint : IntervalIntegrable
      (fun s : ℝ => 4*((d:ℝ)/order d)*scale s *
        (1 / thermalFactor d s - (Real.exp (2*s))^2)) volume 0 t :=
    hderivCont.continuousOn.intervalIntegrable_of_Icc ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont
    (fun s hs => dampedGap_hasDerivAt hd s) hint
  have hnonneg : 0 ≤ ∫ s in 0..t,
      4*((d:ℝ)/order d)*scale s *
        (1 / thermalFactor d s - (Real.exp (2*s))^2) :=
    intervalIntegral.integral_nonneg ht fun s hs => by
      have hs0 : 0 ≤ s := hs.1
      have hss : 0 ≤ scale s := by
        unfold scale
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have hex := clock_inverse_bound hd hs0
      positivity
  have hzero := dampedGap_zero d
  have hgap : 0 ≤ dampedGap d t := by
    rw [hFTC, hzero, sub_zero] at hnonneg
    exact hnonneg
  have hbase : ((d:ℝ)/order d) * (Real.exp (2*t)-1)^2 ≤
      fisherClock d t / thermalFactor d t := by
    exact (sub_nonneg.mp hgap)
  have hscale : Real.exp (2*t)-1 = Real.exp (2*t) * scale t := by
    unfold scale
    rw [mul_sub, mul_one, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hbase hRpos.le
  rw [mul_div_cancel₀ _ hRpos.ne'] at hmul
  rw [hscale] at hmul
  linarith only [hmul]

#print axioms damped_clock

end
end Landau.Sharp
