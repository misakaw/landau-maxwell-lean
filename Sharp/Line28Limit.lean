module
public import Sharp.Line28Base
public import Sharp.SmallParabolicProfile28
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

namespace Line
open Delta Two
variable {k i j : Fin d} {x c v A Y Z B T : ℝ}

theorem top_expand (hd : 2 ≤ d) (t x h : ℝ) :
    top d t x h = (x*(2*(d:ℝ)*Small.axisGap d t)+h)/Small.axisVar d t := by
  have hq := order_pos hd
  have hv : cap d t = Small.axisVar d t := by
    rw [cap,Axial.cap,Small.axisVar,unit_eq,order_eq]
  rw [top,hv]
  have he : 2*base d t-order d*speed (order d) (thermalFactor d t) =
      2*(d:ℝ)*Small.axisGap d t := by
    rw [base,massB,unit_eq,Small.axisGap,speed,Axial.n,order_eq]
    field_simp
  rw [he]

theorem low_expand (hd : 2 ≤ d) (t x h : ℝ) :
    low d t x h =
    (x*(relaxationRate d/2*thermalFactor d t)+h)/(1-thermalFactor d t) := by
  unfold low speed
  rw [rel_eq hd]
  ring

variable {X H : ℝ → ℝ}

theorem top_limit (hd : 2 ≤ d)
    (hx : Tendsto (fun s => X s / s) (𝓝[>] (0:ℝ)) (𝓝 1))
    (hh : Tendsto (fun s => H s / s^2) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun s => top d s (X s) (H s)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hp := relaxationRate_pos hd
  have ha := ((hx.mul ((Small.gap_slope hd).const_mul (2*(d:ℝ)))).add hh).div
    (Small.var_slope hd) (by positivity)
  have he : (1*(2*(d:ℝ)*(4/order d))+0)/(2*relaxationRate d) = 1 := by
    rw [div_eq_iff (by positivity : 2*relaxationRate d ≠ 0)]
    unfold relaxationRate
    ring
  rw [he] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  rw [Pi.div_apply,top_expand hd,← mul_div_assoc,div_mul_div_comm,← sq,← add_div,
    div_div_div_cancel_right₀ (by positivity)]

theorem low_limit (hd : 2 ≤ d)
    (hx : Tendsto (fun s => X s / s) (𝓝[>] (0:ℝ)) (𝓝 1))
    (hh : Tendsto (fun s => H s / s) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun s => low d s (X s) (H s)) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
  have hp := relaxationRate_pos hd
  have hs : Tendsto (fun s => (1-thermalFactor d s)/s) (𝓝[>] (0:ℝ))
      (𝓝 (relaxationRate d)) :=
    Chord.first_limit (by simp [thermalFactor])
      (((Chord.thermal_ode d 0).const_sub 1).congr_deriv (by simp [thermalFactor]))
  have ht := Small.factor_one d (τ:=id) tendsto_id
  have ha := ((hx.mul (ht.const_mul (relaxationRate d/2))).add hh).div hs hp.ne'
  rw [show (1*(relaxationRate d/2*1)+0)/relaxationRate d = 1/2 by field_simp;ring] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hu
  have hs' : 0 < s := hu
  rw [Pi.div_apply,low_expand hd,div_mul_eq_mul_div,← add_div,
    div_div_div_cancel_right₀ hs'.ne']
  rfl

#print axioms top_limit
#print axioms low_limit

end Line

end Dual

end
end Landau.Sharp
