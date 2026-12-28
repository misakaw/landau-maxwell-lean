module
public import Sharp.Slide28Window
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk

theorem width_eq (t : ℝ) :
    bandClock 3 0 t = scale t^2*(3-scale t)/2 := by
  have he := unit_power t 2
  have hf := unit_power t 6
  norm_num only [Nat.cast_ofNat] at he hf
  rw [bandClock,fisherClock,scale,thermalFactor,show relaxationRate 3 = 6 by
    norm_num [relaxationRate,order],← he,← hf,Early.q3]
  ring

theorem scale_eq (t : ℝ) : scale t = Axial.timeX t*(2-Axial.timeX t) := by
  have he := unit_power t 2
  norm_num only [Nat.cast_ofNat] at he
  rw [scale,← he,y]
  ring

/-- The bound keeps the deterministic mean of the angular velocity
separate. The factor six is sharp as time goes to zero. -/
theorem clock_lower (ht : 0 < t) :
    6*Axial.timeX t*Real.exp (-2*t)*scale t ≤ 2*bandClock 3 0 t := by
  have hx := Axial.timeX_pos ht
  have hy : 0 < y (Axial.timeX t) := by
    rw [y,Axial.timeX,sub_sub_cancel]
    exact Real.exp_pos _
  have hz : y (Axial.timeX t) ≤ 1 := sub_le_self _ hx.le
  have he := unit_power t 2
  norm_num only [Nat.cast_ofNat] at he
  have ha : 0 ≤ 2+4*y (Axial.timeX t)-(y (Axial.timeX t))^2 := by
    nlinarith only [hy,hz]
  have hh : 6*Axial.timeX t*Real.exp (-2*t) ≤ scale t*(3-scale t) := by
    have hq := mul_nonneg (sq_nonneg (Axial.timeX t)) ha
    rw [← he,scale_eq]
    unfold y at hq ⊢
    linarith only [hq]
  rw [width_eq]
  linarith only [mul_le_mul_of_nonneg_right hh (scale_range ht).1.le]

theorem speed_allowance (ht : 0 < t) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-2*t)*scale t*u/(2*bandClock 3 0 t) ≤ u/(6*Axial.timeX t) := by
  have hv : 0 < bandClock 3 0 t := bandClock_pos_of_pos Early.h3 le_rfl zero_le_one ht
  have hx := Axial.timeX_pos ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (clock_lower ht) hu]

#print axioms speed_allowance

end Prompt.Slide

end Dual

end
end Landau.Sharp
