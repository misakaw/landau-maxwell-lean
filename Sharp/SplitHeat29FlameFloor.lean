module
public import Sharp.SplitHeat29FlameTray
public import Sharp.Lift29HotPaid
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

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
open Rectangle
variable {T : ℝ}

/-- A lower bound on the actual hot convolution variance. -/
theorem variance_floor (hd : 4 ≤ d) (ht : 0 < T) (hy : scale T ≤ 1/10) :
    (1+beta d)*scale T^2*(1-scale T/4) ≤ bandClock d 0 T := by
  have hd' : 2 ≤ d := by omega
  refine Rectangle.compare (f:=fun t => (1+beta d)*scale t^2*(1-scale t/4)) ht 2 ?_
    (fun t => (((Chord.scale_ode t).pow 2).const_mul (1+beta d)).mul
      (((Chord.scale_ode t).div_const 4).const_sub 1)) (bandClock_hasDerivAt hd') ?_
  · simp [scale,bandClock_zero]
  intro t hh
  have hx := positive hh.1
  have hx' := (increases hh.2.le).trans hy
  have hj := (Rectangle.small hd).1
  have hj' := (Rectangle.small hd).2
  have hr := (thermal_window hd hh.1 (by linarith only [hx'])).2
  have hc : 0 ≤ 3/4-scale t/2-2*beta d := by linarith only [hx',hj']
  have hb := mul_nonneg (show 0 ≤ (1+beta d)*scale t^2 by positivity) hc
  have he : 0 ≤ beta d*(1+beta d)*(1+2*beta d)*scale t^3 := by positivity
  have hk : 0 ≤ beta d*scale t^4 := by positivity
  unfold Rectangle.poly at hr
  norm_num
  linarith only [hb,he,hk,hr]

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d}

theorem scaled_info (hd : 4 ≤ d) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (ht : 0 < T) (hy : scale T ≤ 1/10) (k : Fin d) :
    (1+beta d)*scale T^2*tagInfo B (tagLogKernel B 0 T) k ≤ 1+4*scale T/15 := by
  have hs : Standard B.start := he ▸ hv.normal 0 le_rfl
  have hm : MinDiffusion B.start 0 := he ▸ min_zero hv
  have hi : tagInfo B (tagLogKernel B 0 T) k ≤ (bandClock d 0 T)⁻¹ :=
    tag_info_bound fun a => (tag_prepared hv.dim hs hm ht a).2 k
  have hj := (Rectangle.small hd).1
  have hx := positive ht
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (bandClock_pos_of_pos hv.dim hm.1 hm.2.1 ht)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (variance_floor hd ht hy) (by positivity))
  rw [mul_left_comm]
  refine le_mul_of_one_le_right (by positivity) ?_
  linarith only [mul_nonneg hx.le (sub_nonneg.mpr hy),hx]

#print axioms variance_floor
#print axioms scaled_info

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
