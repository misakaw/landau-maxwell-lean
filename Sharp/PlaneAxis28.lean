module
public import Sharp.ChordGlobal
public import Sharp.SmallVariance
public import Sharp.TagResidual
public import Sharp.AxisExplicit
public import Sharp.AxisBudget28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {μ : Measure (Space 2)} {t : ℝ}

namespace PlaneAxis

def u (t : ℝ) : ℝ := Real.exp (-2*t)
def R (t : ℝ) : ℝ := Real.exp (-8*t)
def s (t : ℝ) : ℝ := 1-u t
def B (t : ℝ) : ℝ := (u t-R t)/3
def M (t : ℝ) : ℝ := (u t)^3-R t
def C (t : ℝ) : ℝ := 1+R t-2*(u t)^2
def E (t : ℝ) : ℝ := 1-R t
def chi (t : ℝ) : ℝ := 1-Real.exp (-t)

/-- `clockPosition` uses a linear rescaling of the unit clock. The endpoint
perturbation in the note induces `chi (t*r)` at an interior physical time,
which is not the linear interpolation `r*chi t`. -/
theorem nonlinear_clock_not_linear (ht : 0 < t) : chi (t/2) ≠ chi t/2 := by
  have hz : 0 < Real.exp (-t/2) := Real.exp_pos _
  have hzlt : Real.exp (-t/2) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hexp : Real.exp (-t) = Real.exp (-t/2)^2 := by
    calc
      Real.exp (-t) = Real.exp ((-t/2)+(-t/2)) := by congr 1; ring
      _ = Real.exp (-t/2) * Real.exp (-t/2) := Real.exp_add _ _
      _ = Real.exp (-t/2)^2 := by ring
  rw [chi,chi,hexp]
  intro heq
  have htdiv : -(t/2) = -t/2 := by ring
  rw [htdiv] at heq
  let z : ℝ := Real.exp (-t/2)
  have hzlt' : z < 1 := hzlt
  have heq' : 1-z = (1-z^2)/2 := by simpa [z] using heq
  have hzero : (1-z)^2 = 0 := by nlinarith [heq']
  have hpos : 0 < (1-z)^2 := sq_pos_of_ne_zero (ne_of_gt (sub_pos.mpr hzlt'))
  linarith

theorem linear_clock_step (ha : 0 ≤ t) (r : ℝ) :
    (clockSystem μ t).step r = (physical μ).step (t*r) :=
  clock_step μ ha r

theorem thermal_two (t : ℝ) : thermalFactor 2 t = R t := by
  have hr : relaxationRate 2 = 8 := by norm_num [relaxationRate, order]
  unfold thermalFactor R
  rw [hr]

theorem fisher_two (t : ℝ) : fisherClock 2 t = s t-B t := by
  rw [fisherClock, thermal_two]
  simp [s,B,u,order]
  ring

theorem angular_two (t : ℝ) : Chord.angularWidth 2 t = M t := by
  rw [Chord.angularWidth]
  have hdamp : Chord.damp 2 = 6 := by norm_num [Chord.damp,order]
  rw [hdamp,thermal_two]
  unfold M u
  have he : Real.exp (-6*t) = Real.exp (-2*t)^3 := by
    calc
      Real.exp (-6*t) = Real.exp ((-2*t)+(-2*t)+(-2*t)) := by congr 1; ring
      _ = Real.exp (-2*t)^3 := by
        simp only [Real.exp_add]
        ring
  rw [he]
  norm_num [order]

theorem bands_two (t : ℝ) : bandClock 2 0 t = s t-B t ∧ bandClock 2 2 t = s t+B t := by
  constructor
  · simp [bandClock,fisher_two,s]
  · unfold bandClock
    rw [fisher_two]
    unfold s u
    ring

theorem mean_width_hot (h : diffusivity μ ⟨0,by omega⟩ = 0) (t : ℝ) :
    Chord.meanWidth μ t ⟨0,by omega⟩ = s t-M t := by
  rw [Chord.meanWidth,Chord.offset,h,angular_two]
  unfold scale s u
  ring

theorem mean_width_cold (h : diffusivity μ ⟨1,by omega⟩ = 2) (t : ℝ) :
    Chord.meanWidth μ t ⟨1,by omega⟩ = s t+M t := by
  rw [Chord.meanWidth,Chord.offset,h,angular_two]
  unfold scale s u
  ring

theorem chord_hot (h : diffusivity μ ⟨0,by omega⟩ = 0) (t : ℝ) :
    chordInfo μ 0 2 t ⟨0,by omega⟩ =
      (s t+M t)/((s t-B t)*(s t+B t)) := by
  obtain ⟨h0,h2⟩ := bands_two t
  rw [chordInfo,h0,h2,mean_width_hot h]
  ring

theorem chord_cold (h : diffusivity μ ⟨1,by omega⟩ = 2) (t : ℝ) :
    chordInfo μ 0 2 t ⟨1,by omega⟩ =
      (s t-M t)/((s t-B t)*(s t+B t)) := by
  obtain ⟨h0,h2⟩ := bands_two t
  rw [chordInfo,h0,h2,mean_width_cold h]
  ring

theorem variance_hot (hd : 2 ≤ 2) (h : diffusivity μ ⟨0,by omega⟩ = 0) (t : ℝ) :
    clockVar μ t ⟨0,by omega⟩ = C t := by
  rw [Small.var_expand hd μ _ t,h]
  unfold C Small.axisVar Small.axisGap u
  rw [thermal_two]
  norm_num [order]

theorem variance_cold (hd : 2 ≤ 2) (h : diffusivity μ ⟨1,by omega⟩ = 2) (t : ℝ) :
    clockVar μ t ⟨1,by omega⟩ = E t := by
  rw [Small.var_expand hd μ _ t,h]
  unfold E Small.axisVar Small.axisGap
  rw [thermal_two]
  norm_num [order]
  ring

theorem half_hot (hd : 2 ≤ 2) (h : diffusivity μ ⟨0,by omega⟩ = 0) (t : ℝ) :
    clockVarHalf μ t 0 = 4*((u t)^2-R t) := by
  change diffusivity μ 0 = 0 at h
  rw [Small.half_expand hd μ 0 t,h]
  unfold Small.axisGap u
  rw [thermal_two]
  norm_num [order]

theorem half_cold (hd : 2 ≤ 2) (h : diffusivity μ ⟨1,by omega⟩ = 2) (t : ℝ) :
    clockVarHalf μ t 1 = 4*R t := by
  change diffusivity μ 1 = 2 at h
  rw [Small.half_expand hd μ 1 t,h]
  unfold Small.axisGap Small.axisRate
  rw [thermal_two]
  norm_num [relaxationRate,order]
  ring

theorem projection_hot (hd : 2 ≤ 2)
    (h : diffusivity μ 0 = 0) :
    chi t * clockProjection μ t 0 = 4*chi t*((u t)^2-R t)/C t := by
  have hv : clockVar μ t 0 = C t := by
    simpa using variance_hot hd (show diffusivity μ ⟨0,by omega⟩ = 0 by simpa using h) t
  unfold clockProjection
  rw [half_hot hd h t,hv]
  ring

theorem projection_cold (hd : 2 ≤ 2)
    (h : diffusivity μ 1 = 2) :
    chi t * clockProjection μ t 1 = 4*chi t*R t/E t := by
  have hv : clockVar μ t 1 = E t := by
    simpa using variance_cold hd (show diffusivity μ ⟨1,by omega⟩ = 2 by simpa using h) t
  unfold clockProjection
  rw [half_cold hd h t,hv]
  ring

theorem hot_residual_explicit (hd : 2 ≤ 2) (hs : Standard μ) (ht : 0 < t)
    (h : diffusivity μ 0 = 0) :
    clockResidual hd hs t 0 (clockProjection μ t 0) =
      clockSpeedSq μ t/2 +
        Real.exp (-6*t)*(9-1/(2*t)) +
        (∫ x in (0:ℝ)..1,
          clockAxisJ μ 0 t x*(1/2)+clockAxisJ μ 1 t x*(-1/2)) -
        8*(u t)^2 - (4*((u t)^2-R t))^2/C t := by
  have hdiag : diagonal μ 0 = 2 := by
    unfold diffusivity at h
    norm_num [order] at h
    linarith
  have hv : clockVar μ t 0 = C t := by
    simpa using variance_hot hd (show diffusivity μ ⟨0,by omega⟩ = 0 by simpa using h) t
  have hh : clockVarHalf μ t 0 = 4*((u t)^2-R t) := by
    simpa using half_hot hd (show diffusivity μ ⟨0,by omega⟩ = 0 by simpa using h) t
  have hC : C t ≠ 0 := by
    rw [← hv]
    exact (clockVar_pos hd hs ht 0).ne'
  unfold clockResidual clockProjection
  rw [hdiag,hv,hh]
  rw [clockCoordSpeed_explicit hd hs 0 ht]
  simp only [Fin.sum_univ_two, hdiag]
  unfold clockAxisG
  norm_num [order]
  unfold u R
  field_simp [hC]
  ring

theorem cold_residual_explicit (hd : 2 ≤ 2) (hs : Standard μ) (ht : 0 < t)
    (h : diffusivity μ 1 = 2) :
    clockResidual hd hs t 1 (clockProjection μ t 1) =
      clockSpeedSq μ t/2 -
        Real.exp (-6*t)*(9-1/(2*t)) +
        (∫ x in (0:ℝ)..1,
          clockAxisJ μ 1 t x*(1/2)+clockAxisJ μ 0 t x*(-1/2)) -
        (4*R t)^2/E t := by
  have hdiag : diagonal μ 1 = 0 := by
    unfold diffusivity at h
    norm_num [order] at h
    linarith
  have hv : clockVar μ t 1 = E t := by
    simpa using variance_cold hd (show diffusivity μ ⟨1,by omega⟩ = 2 by simpa using h) t
  have hh : clockVarHalf μ t 1 = 4*R t := by
    simpa using half_cold hd (show diffusivity μ ⟨1,by omega⟩ = 2 by simpa using h) t
  have hE : E t ≠ 0 := by
    rw [← hv]
    exact (clockVar_pos hd hs ht 1).ne'
  unfold clockResidual clockProjection
  rw [hdiag,hv,hh]
  rw [clockCoordSpeed_explicit hd hs 1 ht]
  simp only [Fin.sum_univ_two, hdiag]
  unfold clockAxisG
  norm_num [order]
  unfold R
  field_simp [hE]
  ring

theorem hot_residual_projection (hd : 2 ≤ 2) (hs : Standard μ) (ht : 0 < t)
    (h : diffusivity μ 0 = 0) :
    clockResidual hd hs t 0 (clockProjection μ t 0) =
      clockCoordSpeed hd hs 0 t - 8*(u t)^2 - (4*((u t)^2-R t))^2/C t := by
  have hdiag : diagonal μ 0 = 2 := by
    unfold diffusivity at h
    norm_num [order] at h
    linarith
  have hv : clockVar μ t 0 = C t := by
    simpa using variance_hot hd (show diffusivity μ ⟨0,by omega⟩ = 0 by simpa using h) t
  have hh : clockVarHalf μ t 0 = 4*((u t)^2-R t) := by
    simpa using half_hot hd (show diffusivity μ ⟨0,by omega⟩ = 0 by simpa using h) t
  have hC : C t ≠ 0 := by
    rw [← hv]
    exact (clockVar_pos hd hs ht 0).ne'
  unfold clockResidual clockProjection
  rw [hdiag,hv,hh]
  field_simp [hC]
  unfold u R
  ring

theorem cold_residual_projection (hd : 2 ≤ 2) (hs : Standard μ) (ht : 0 < t)
    (h : diffusivity μ 1 = 2) :
    clockResidual hd hs t 1 (clockProjection μ t 1) =
      clockCoordSpeed hd hs 1 t - (4*R t)^2/E t := by
  have hdiag : diagonal μ 1 = 0 := by
    unfold diffusivity at h
    norm_num [order] at h
    linarith
  have hv : clockVar μ t 1 = E t := by
    simpa using variance_cold hd (show diffusivity μ ⟨1,by omega⟩ = 2 by simpa using h) t
  have hh : clockVarHalf μ t 1 = 4*R t := by
    simpa using half_cold hd (show diffusivity μ ⟨1,by omega⟩ = 2 by simpa using h) t
  have hE : E t ≠ 0 := by
    rw [← hv]
    exact (clockVar_pos hd hs ht 1).ne'
  unfold clockResidual clockProjection
  rw [hdiag,hv,hh]
  field_simp [hE]
  ring

theorem hot_residual_budget (hd : 2 ≤ 2) (hs : Standard μ) (ht : 0 < t)
    (h : diffusivity μ 0 = 0) :
    clockResidual hd hs t 0 (clockProjection μ t 0) ≤
      Speed.bound μ 0 (clockAxisG 2) t (order 2) 1 -
        8*(u t)^2 - (4*((u t)^2-R t))^2/C t := by
  rw [hot_residual_projection hd hs ht h]
  have hb := Speed.clock_axis_bound_hot hd hs ht 0 h (by norm_num)
  have hk : relaxationRate 2*t/(0+relaxationRate 2*t) = 1 := by
    simp only [zero_add]
    field_simp [ne_of_gt (relaxationRate_pos hd)]
  rw [hk] at hb
  exact sub_le_sub_right (sub_le_sub_right hb (8*(u t)^2))
    ((4*((u t)^2-R t))^2/C t)

theorem cold_residual_budget (hd : 2 ≤ 2) (hs : Standard μ) (ht : 0 < t)
    (h : diffusivity μ 1 = 2) :
    clockResidual hd hs t 1 (clockProjection μ t 1) ≤
      Speed.bound μ 1 (clockAxisG 2) t (order 2) 1 - (4*R t)^2/E t := by
  rw [cold_residual_projection hd hs ht h]
  have hb := Speed.clock_axis_bound_cold hd hs ht 1
  exact sub_le_sub_right hb _

theorem clock_projection_scaled (i : Fin 2) :
    chi t * clockProjection μ t i =
      chi t * clockVarHalf μ t i / clockVar μ t i := by
  unfold clockProjection
  ring

theorem rank_one_price_identity (hd : 2 ≤ 2) (hs : Standard μ) (ht : 0 < t)
    (hh : diffusivity μ 0 = 0)
    (hc : diffusivity μ 1 = 2) :
    chi t * clockPrice hd hs t (chordInfo μ 0 2 t) (clockProjection μ t) =
      chi t * (clockProjection μ t 0 + clockProjection μ t 1) +
      Real.sqrt (chordInfo μ 0 2 t 0 - 1/C t) *
        Real.sqrt (chi t^2) * Real.sqrt (clockResidual hd hs t 0 (clockProjection μ t 0)) +
      Real.sqrt (chordInfo μ 0 2 t 1 - 1/E t) *
        Real.sqrt (chi t^2) * Real.sqrt (clockResidual hd hs t 1 (clockProjection μ t 1)) := by
  have hvh : clockVar μ t 0 = C t := variance_hot hd hh t
  have hvc : clockVar μ t 1 = E t := variance_cold hd hc t
  unfold clockPrice
  simp only [Fin.sum_univ_two]
  rw [hvh,hvc]
  have hchi : 0 ≤ chi t := by
    unfold chi
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hchi]
  ring

end PlaneAxis

end
end Landau.Sharp
