module
public import Sharp.SplitHeat29RectangleShift
public import Sharp.Pack29BandEval
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Band
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreBand
open Rectangle

variable {j t : ℝ}

/-- A cubic bound for physical time in the scale coordinate. -/
theorem elapsed (ht : 0 < t) (hy : scale t ≤ 1/3) :
    t ≤ scale t*(2+scale t+(scale t)^2)/4 := by
  refine Rectangle.compare (f:=fun s => s)
    (g:=fun s => scale s*(2+scale s+(scale s)^2)/4) ht 0 ?_ hasDerivAt_id'
    (fun s => ((Chord.scale_ode s).mul (((Chord.scale_ode s).const_add 2).add
      ((Chord.scale_ode s).pow 2))).div_const 4) ?_
  · simp [scale]
  intro s hs
  have h : 0 ≤ 1-3*scale s := by linarith only [(increases hs.2.le).trans hy]
  norm_num
  linarith only [mul_nonneg (sq_nonneg (scale s)) h]

def wall (j a t : ℝ) := 1-(1+j)*scale t*(1-j*scale t*a/4)

theorem wall_deriv (j a t : ℝ) :
    HasDerivAt (wall j a)
      (2*(1+j)*(1-scale t)*(j*scale t*a/2-1)) t := by
  have h := Chord.scale_ode t
  apply (((h.const_mul (1+j)).mul
    ((((h.const_mul j).mul_const a).div_const 4).const_sub 1)).const_sub 1).congr_deriv
  ring

theorem walls (ht : 0 ≤ t) (hy : scale t ≤ 1/3) (hj : j ∈ Ioc (0:ℝ) (1/3)) :
    decay (1+j) t ∈ Icc (wall j 2 t) (wall j 3 t) := by
  rcases ht.eq_or_lt with ht|ht
  · simp [← ht,wall,scale,decay]
  have hj' : 0 ≤ 1+j := by linarith only [hj.1]
  constructor
  · refine Rectangle.compare ht (2*(1+j)) ?_ (wall_deriv j 2) (decay_deriv (1+j)) ?_
    · simp [wall,scale,decay]
    intro s _
    have h : 0 ≤ 1-j := by linarith only [hj.2]
    unfold wall
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hj.1.le hj') h)
      (sq_nonneg (scale s))]
  refine Rectangle.compare ht (2*(1+j)) ?_ (decay_deriv (1+j)) (wall_deriv j 3) ?_
  · simp [wall,scale,decay]
  intro s hs
  have h : 0 ≤ 2-3*(1-j)*scale s := by
    linarith only [(increases hs.2.le).trans hy,mul_pos hj.1 (positive hs.1)]
  unfold wall
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hj.1.le hj') (positive hs.1).le) h]

theorem wall_input (ht : 0 ≤ t) (hy : scale t ≤ 1/3) (hj : j ∈ Ioc (0:ℝ) (1/3)) :
    ∃ a ∈ Icc (2:ℝ) 3, decay (1+j) t = wall j a t := by
  have hc : Continuous fun a => wall j a t := by unfold wall; fun_prop
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc (by norm_num : (2:ℝ) ≤ 3) hc.continuousOn
    (walls ht hy hj)
  exact ⟨a,ha,h.symm⟩

#print axioms wall_input
#print axioms elapsed

end Band

end SplitHeat
end Dual
end
end Landau.Sharp
