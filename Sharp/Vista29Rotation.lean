module
public import Sharp.SplitHeat29RectangleCompare
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle
variable {t j : ℝ}

/-- First moment of a cold direction in normalized physical time. -/
def rho (j t : ℝ) := Real.exp (-(1-j)*t)

def deviation (j t : ℝ) := j + (1-j)*(1-scale t) - (rho j t)^2

theorem rho_sq (j t : ℝ) :
    (rho j t)^2 = Real.exp ((-2*(1-j))*t) := by
  rw [rho,sq,← Real.exp_add]
  congr 1
  ring

theorem derivative (j t : ℝ) :
    HasDerivAt (deviation j) (2*j*(1-j)*scale t-2*(1-j)*deviation j t) t := by
  have he : HasDerivAt (fun s => (rho j s)^2)
      (Real.exp ((-2*(1-j))*t)*(-2*(1-j)*1)) t := by
    simp_rw [rho_sq]
    exact ((hasDerivAt_id' t).const_mul (-2*(1-j))).exp
  refine (((((Chord.scale_ode t).const_sub 1).const_mul (1-j)).const_add j).sub he).congr_deriv ?_
  unfold deviation
  rw [rho_sq]
  ring

theorem deviation_time (hj : j ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    deviation j t ∈ Icc 0 (2*j*(1-j)*t^2) := by
  have h₀ := hj.1
  have h₁ := sub_nonneg.mpr hj.2
  have hz : deviation j 0 = 0 := by simp [deviation,rho,scale]
  constructor
  · refine compare (f:=fun _ => 0) ht (2*(1-j)) (le_of_eq hz.symm)
      (fun s => hasDerivAt_const s 0) (derivative j) ?_
    intro s hs
    have h₂ := positive hs.1
    linarith only [show 0 ≤ j*(1-j)*scale s by positivity]
  refine compare (g:=fun s => 2*j*(1-j)*s^2) ht (2*(1-j)) (by simp [hz])
    (derivative j) (fun s => ((hasDerivAt_id' s).pow 2).const_mul (2*j*(1-j))) ?_
  intro s hs
  have he : scale s ≤ 2*s := by
    unfold scale
    linarith only [Real.add_one_le_exp (-2*s)]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ j*(1-j) by positivity),
    show 0 ≤ j*(1-j)^2*s^2 by positivity]

theorem interval_bounds (hj : j ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    (rho j t)^2 ∈ Icc (0:ℝ) 1 ∧
    1-(rho j t)^2 ≤ (1-j)*scale t/(1-scale t) ∧
    deviation j t ∈ Icc 0 (j*(1-j)*scale t^2/(2*(1-scale t)^2)) := by
  have h₀ := hj.1
  have h₁ := sub_nonneg.mpr hj.2
  have hu := remaining t
  have he : 2*t*(1-scale t) ≤ scale t := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*t))
      (Real.exp_pos (-2*t)).le
    rw [← Real.exp_add,show 2*t+-2*t = 0 by ring,Real.exp_zero] at h
    unfold scale
    linarith only [h]
  have hd := deviation_time hj ht
  refine ⟨⟨sq_nonneg _,?_⟩,?_,hd.1,?_⟩
  · rw [rho_sq,Real.exp_le_one_iff]
    linarith only [mul_nonneg h₁ ht.le]
  · rw [rho_sq,le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left he h₁,
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((-2*(1-j))*t)) hu.le]
  refine hd.2.trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) he 2) (show 0 ≤ j*(1-j) by positivity)]

#print axioms deviation_time
#print axioms interval_bounds

end Vista
end
end Landau.Sharp
