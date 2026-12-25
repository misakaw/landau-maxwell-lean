module
public import Sharp.ExactCold
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def clockGap (d : ℕ) (t : ℝ) := ((d:ℝ)/order d)*scale t^2-fisherClock d t

def clockGapRatio (d : ℕ) (t : ℝ) := clockGap d t/thermalFactor d t

theorem clockGap_hasDerivAt {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (clockGap d)
      (4*((d:ℝ)/order d)*(((d:ℝ)/order d)-1)*scale t^2-
        4*((d:ℝ)/order d)*clockGap d t) t := by
  have hs : HasDerivAt scale (2*Real.exp (-2*t)) t := by
    unfold scale
    have hu := (((hasDerivAt_id' t).const_mul (-2)).exp)
    convert (hasDerivAt_const t 1).sub hu using 1
    ring_nf
  have hf := fisherClock_hasDerivAt hd t
  have hbase := ((hs.pow 2).const_mul ((d:ℝ)/order d)).sub hf
  have hden : 1+2/order d = ((d:ℝ)+1)/order d := by
    rw [show order d = (d:ℝ)-1 by rfl]
    have hd' : (1:ℝ) < (d:ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hq : (0:ℝ) < (d:ℝ)-1 := by linarith
    field_simp [hq.ne']
    ring_nf
  have hrate : relaxationRate d = 4*((d:ℝ)/order d) := by
    unfold relaxationRate
    ring
  have hExp : Real.exp (-relaxationRate d*t) =
      Real.exp (-4*((d:ℝ)/order d)*t) := by
    congr 1
    rw [hrate]
    ring
  unfold clockGap
  convert hbase using 1
  simp only [fisherClock, scale, thermalFactor]
  rw [hden, hExp]
  simp only [order] at hbase ⊢
  have hqpos : (0:ℝ) < (d:ℝ)-1 := by
    have hd1 : (1:ℝ) < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
    linarith
  norm_num
  field_simp [hqpos.ne', show (1+(d:ℝ)) ≠ 0 by positivity]
  ring_nf

theorem clockGapRatio_hasDerivAt {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (clockGapRatio d)
      (4*((d:ℝ)/order d)*(((d:ℝ)/order d)-1)*scale t^2/
        thermalFactor d t) t := by
  have hRpos := thermalFactor_pos d t
  have hR : HasDerivAt (fun s : ℝ => thermalFactor d s)
      (-(relaxationRate d)*thermalFactor d t) t := by
    have hlin : HasDerivAt (fun s : ℝ => (-relaxationRate d)*s)
        (-relaxationRate d) t := by
      convert (hasDerivAt_const t (-relaxationRate d)).mul (hasDerivAt_id t) using 1
      · funext s
        simp
      · simp
    simpa [thermalFactor, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (-(relaxationRate d)*t)).comp t hlin
  have hquot := (clockGap_hasDerivAt hd t).div hR hRpos.ne'
  have hrate : relaxationRate d = 4*((d:ℝ)/order d) := by
    unfold relaxationRate
    ring
  unfold clockGapRatio
  convert hquot using 1
  field_simp
  rw [hrate]
  ring

theorem clock_ceiling {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    fisherClock d t ≤ ((d:ℝ)/order d)*scale t^2 := by
  have hp : 0 < (d:ℝ)/order d := div_pos (by positivity) (order_pos hd)
  have hq : 1 ≤ (d:ℝ)/order d := by
    rw [le_div_iff₀ (order_pos hd)]
    unfold order
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  have hRpos := thermalFactor_pos d t
  have hratioC : ContinuousOn (clockGapRatio d) (Icc 0 t) := by
    have hnum : Continuous (clockGap d) := by
      unfold clockGap
      exact (continuous_const.mul ((by unfold scale; fun_prop : Continuous scale).pow 2)).sub
        (fisherClock_contDiff d).continuous
    have hden : Continuous (thermalFactor d) := by
      unfold thermalFactor relaxationRate
      fun_prop
    have hdenne : ∀ x, thermalFactor d x ≠ 0 := fun x => (thermalFactor_pos d x).ne'
    exact (hnum.div hden hdenne).continuousOn
  have hderivC : Continuous (fun x : ℝ =>
      4*((d:ℝ)/order d)*(((d:ℝ)/order d)-1)*scale x^2/thermalFactor d x) := by
    have hscale : Continuous scale := by unfold scale; fun_prop
    have hR : Continuous (thermalFactor d) := by
      unfold thermalFactor relaxationRate
      fun_prop
    exact (continuous_const.mul (hscale.pow 2)).div hR
      (fun x => (thermalFactor_pos d x).ne')
  have hint : IntervalIntegrable (fun x : ℝ =>
      4*((d:ℝ)/order d)*(((d:ℝ)/order d)-1)*scale x^2/thermalFactor d x)
      volume 0 t := hderivC.continuousOn.intervalIntegrable_of_Icc ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hratioC
    (fun x _ => clockGapRatio_hasDerivAt hd x) hint
  have hnonneg : 0 ≤ ∫ x in (0:ℝ)..t,
      4*((d:ℝ)/order d)*(((d:ℝ)/order d)-1)*scale x^2/thermalFactor d x := by
    apply intervalIntegral.integral_nonneg ht
    intro x hx
    have hs : 0 ≤ scale x := by
      unfold scale
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hx.1]))
    have hn : 0 ≤ ((d:ℝ)/order d)-1 := sub_nonneg.mpr hq
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (div_pos (by positivity) (order_pos hd)).le) hn) (sq_nonneg (scale x)))
      (thermalFactor_pos d x).le
  have hzero : clockGapRatio d 0 = 0 := by
    unfold clockGapRatio clockGap
    have hs0 : scale 0 = 0 := by simp [scale]
    have hf0 := fisherClock_zero d
    have hr0 : thermalFactor d 0 = 1 := by simp [thermalFactor]
    rw [hs0, hf0, hr0]
    norm_num
  have hratio : 0 ≤ clockGapRatio d t := by
    rw [hFTC, hzero, sub_zero] at hnonneg
    exact hnonneg
  have hgap : 0 ≤ clockGap d t := by
    have h := mul_nonneg hratio hRpos.le
    rw [clockGapRatio, div_mul_cancel₀ _ hRpos.ne'] at h
    exact h
  unfold clockGap at hgap
  linarith

#print axioms clock_ceiling
end
end Landau.Sharp
