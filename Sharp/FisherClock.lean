module
public import Sharp.ThermalSource

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ}

def fisherClock (d : ℕ) (t : ℝ) : ℝ :=
  1 - Real.exp (-2*t) -
    (Real.exp (-2*t) - thermalFactor d t) / (1 + 2 / order d)

def bandClock (d : ℕ) (δ t : ℝ) : ℝ :=
  (1-δ) * fisherClock d t + δ * (1 - Real.exp (-2*t))

theorem fisherClock_zero (d : ℕ) : fisherClock d 0 = 0 := by
  simp [fisherClock, thermalFactor]

theorem fisherClock_hasDerivAt (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (fisherClock d) (2 * ((1 - thermalFactor d t) - fisherClock d t)) t := by
  have hinnerU : HasDerivAt (fun s : ℝ => -2*s) (-2) t := by
    convert (hasDerivAt_const t (-2)).mul (hasDerivAt_id t) using 1
    · funext s; simp
    · simp
  have hu : HasDerivAt (fun s : ℝ => Real.exp (-2*s))
      (-2 * Real.exp (-2*t)) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-2*t)).comp t hinnerU
  have hinnerR : HasDerivAt (fun s : ℝ => -(relaxationRate d)*s)
      (-(relaxationRate d)) t := by
    convert (hasDerivAt_const t (-(relaxationRate d))).mul (hasDerivAt_id t) using 1
    · funext s; simp
    · simp
  have hR : HasDerivAt (fun s : ℝ => thermalFactor d s)
      (-(relaxationRate d) * thermalFactor d t) t := by
    simpa [thermalFactor, Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (-(relaxationRate d)*t)).comp t hinnerR
  have hq : order d ≠ 0 := ne_of_gt (order_pos hd)
  have hc : 1 + 2 / order d ≠ 0 := by
    have hqp := order_pos hd
    positivity
  have hdplus : (1:ℝ) + (d:ℝ) ≠ 0 := by positivity
  have h := (hasDerivAt_const t 1).sub hu |>.sub
    ((hu.sub hR).div_const (1 + 2 / order d))
  have hq' : (d:ℝ)-1 ≠ 0 := by simpa [order] using hq
  have hden : 1 + 2 / order d = ((d:ℝ)+1) / order d := by
    unfold order
    field_simp [hq']
    ring
  convert h using 1
  · funext s
    simp [fisherClock]
  · simp only [fisherClock]
    rw [hden] at h ⊢
    unfold relaxationRate order at h ⊢
    field_simp [hq', hdplus]
    have hinv : (1+(d:ℝ)) * (1+(d:ℝ))⁻¹ = 1 := mul_inv_cancel₀ hdplus
    have hinvD := congrArg (fun z : ℝ => (d:ℝ)*z) hinv
    have hinvR : thermalFactor d t * ((1+(d:ℝ))*(1+(d:ℝ))⁻¹) =
        thermalFactor d t := by rw [hinv, mul_one]
    have hinvRD := congrArg (fun z : ℝ => (d:ℝ)*z) hinvR
    have hinvU : Real.exp (-2*t) * ((1+(d:ℝ))*(1+(d:ℝ))⁻¹) =
        Real.exp (-2*t) := by rw [hinv, mul_one]
    have hinvUD := congrArg (fun z : ℝ => (d:ℝ)*z) hinvU
    ring_nf at hinvD hinvR hinvRD hinvU hinvUD
    nlinarith [hinv, hinvD, hinvR, hinvRD, hinvU, hinvUD]

@[fun_prop] theorem fisherClock_contDiff (d : ℕ) : ContDiff ℝ ∞ (fisherClock d) := by
  unfold fisherClock thermalFactor relaxationRate
  fun_prop

theorem fisherClock_ac (d : ℕ) (b : ℝ) :
    AbsolutelyContinuousOnInterval (fisherClock d) 0 b := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  unfold fisherClock thermalFactor relaxationRate
  fun_prop

theorem bandClock_zero (d : ℕ) (δ : ℝ) : bandClock d δ 0 = 0 := by
  simp [bandClock, fisherClock_zero]

theorem bandClock_hasDerivAt (hd : 2 ≤ d) {δ : ℝ} (t : ℝ) :
    HasDerivAt (bandClock d δ) (2 * ((1 - (1-δ)*thermalFactor d t) - bandClock d δ t)) t := by
  have hinner : HasDerivAt (fun s : ℝ => -2*s) (-2) t := by
    convert (hasDerivAt_const t (-2)).mul (hasDerivAt_id t) using 1
    · funext s; simp
    · simp
  have hu : HasDerivAt (fun s : ℝ => Real.exp (-2*s))
      (-2 * Real.exp (-2*t)) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-2*t)).comp t hinner
  have h := (fisherClock_hasDerivAt hd t).const_mul (1-δ)
  have hs := (hasDerivAt_const t 1).sub hu
  unfold bandClock
  convert h.add (hs.const_mul δ) using 1
  ring

@[fun_prop] theorem bandClock_contDiff (d : ℕ) (δ : ℝ) : ContDiff ℝ ∞ (bandClock d δ) := by
  unfold bandClock
  fun_prop

theorem bandClock_ac (d : ℕ) (δ b : ℝ) :
    AbsolutelyContinuousOnInterval (bandClock d δ) 0 b := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  unfold bandClock fisherClock thermalFactor relaxationRate
  fun_prop

theorem relaxationRate_ge_four (hd : 2 ≤ d) : 4 ≤ relaxationRate d := by
  have hq := order_pos hd
  have hdq : (d:ℝ) = order d + 1 := by simp [order]
  unfold relaxationRate
  rw [le_div_iff₀ hq]
  nlinarith

theorem thermalFactor_le_sq (hd : 2 ≤ d) (t : ℝ) (ht : 0 ≤ t) :
    thermalFactor d t ≤ (Real.exp (-2*t)) ^ 2 := by
  have hrate := relaxationRate_ge_four hd
  have he : -(relaxationRate d) * t ≤ -4*t := by nlinarith
  have h := Real.exp_le_exp.mpr he
  calc
    Real.exp (-(relaxationRate d)*t) ≤ Real.exp (-4*t) := h
    _ = (Real.exp (-2*t))^2 := by
      rw [show -4*t = (-2*t)+(-2*t) by ring, Real.exp_add]
      ring

def fisherGap (d : ℕ) (t : ℝ) : ℝ :=
  Real.exp (2*t) * (fisherClock d t - scale t ^ 2)

theorem fisherGap_hasDerivAt (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (fisherGap d)
      (2 * Real.exp (2*t) * ((Real.exp (-2*t))^2 - thermalFactor d t)) t := by
  have hinner : HasDerivAt (fun s : ℝ => 2*s) 2 t := by
    convert (hasDerivAt_const t 2).mul (hasDerivAt_id t) using 1
    · funext s; simp
    · simp
  have he : HasDerivAt (fun s : ℝ => Real.exp (2*s))
      (2*Real.exp (2*t)) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (2*t)).comp t hinner
  have hu : HasDerivAt (fun s : ℝ => Real.exp (-2*s))
      (-2*Real.exp (-2*t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => -2*s) (-2) t := by
      convert (hasDerivAt_const t (-2)).mul (hasDerivAt_id t) using 1
      · funext s; simp
      · simp
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-2*t)).comp t hlin
  have hs : HasDerivAt scale (2*Real.exp (-2*t)) t := by
    unfold scale
    convert (hasDerivAt_const t 1).sub hu using 1
    ring
  have ha := fisherClock_hasDerivAt hd t
  have hdiff : HasDerivAt (fun s => fisherClock d s - scale s ^ 2)
      (2*((Real.exp (-2*t))^2 - thermalFactor d t) -
        2*(fisherClock d t-scale t^2)) t := by
    convert ha.sub (hs.pow 2) using 1
    simp [fisherClock, scale]
    ring
  unfold fisherGap
  convert he.mul hdiff using 1
  simp [fisherClock, scale]
  ring

theorem fisherClock_lower (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    scale t ^ 2 ≤ fisherClock d t := by
  have hcont : ContinuousOn (fisherGap d) (Icc 0 t) := by
    have hfa : Continuous (fisherClock d) := (fisherClock_contDiff d).continuous
    have hsa : Continuous scale := by unfold scale; fun_prop
    have hea : Continuous (fun s : ℝ => Real.exp (2*s)) := by fun_prop
    unfold fisherGap
    exact (hea.mul (hfa.sub (hsa.pow 2))).continuousOn
  have hIntCont : Continuous (fun s : ℝ =>
      2*Real.exp (2*s)*((Real.exp (-2*s))^2 - thermalFactor d s)) := by
    unfold thermalFactor relaxationRate
    fun_prop
  have hint : IntervalIntegrable
      (fun s => 2*Real.exp (2*s)*((Real.exp (-2*s))^2 - thermalFactor d s))
      volume 0 t := hIntCont.continuousOn.intervalIntegrable_of_Icc ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont
    (fun s hs => fisherGap_hasDerivAt hd s) hint
  have hnonneg : 0 ≤ ∫ s in 0..t,
      2*Real.exp (2*s)*((Real.exp (-2*s))^2 - thermalFactor d s) :=
    intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (by positivity) ((sub_nonneg.mpr (thermalFactor_le_sq hd s hs.1)))
  have hzero : fisherGap d 0 = 0 := by simp [fisherGap, fisherClock_zero, scale]
  have hgap : 0 ≤ fisherGap d t := by
    rw [hFTC, hzero, sub_zero] at hnonneg
    exact hnonneg
  have hdiff : 0 ≤ fisherClock d t - scale t ^ 2 :=
    (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp (by simpa [fisherGap] using hgap)
  exact sub_nonneg.mp hdiff

theorem bandClock_lower (hd : 2 ≤ d) {δ t : ℝ} (_hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ht : 0 ≤ t) :
    scale t * (scale t + δ * Real.exp (-2*t)) ≤ bandClock d δ t := by
  have hs : 0 ≤ scale t := by
    unfold scale
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hu : 0 ≤ Real.exp (-2*t) := (Real.exp_pos _).le
  have hbase := fisherClock_lower hd ht
  have hmix : (1-δ) * scale t ^ 2 + δ * scale t ≤ bandClock d δ t := by
    unfold bandClock
    exact add_le_add (mul_le_mul_of_nonneg_left hbase (by linarith)) le_rfl
  calc
    scale t * (scale t + δ * Real.exp (-2*t)) =
        (1-δ) * scale t ^ 2 + δ * scale t := by unfold scale; ring
    _ ≤ bandClock d δ t := hmix

end
end Landau.Sharp
