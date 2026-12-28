module
public import Sharp.Early28Price
public import Sharp.Early28Profile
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {ρ : ℕ → Measure (Space 3)} {τ σ : ℕ → ℝ}

theorem scaleSlope : Tendsto (fun t => scale t/t) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  apply Chord.first_limit (by simp [scale])
  apply ((((hasDerivAt_id' (0:ℝ)).const_mul (-2)).exp).const_sub 1).congr_deriv
  norm_num

theorem cap_eq (ht : 0 < t) :
    targetCap t-2 = -Axial.timeX t * (4*Axial.r (Axial.timeX t)+2) /
      (1+Axial.r (Axial.timeX t)) := by
  have hx := Axial.timeX_pos ht
  have hr : 0 < 1+Axial.r (Axial.timeX t) := by
    simp only [Axial.r,Axial.timeX,sub_sub_cancel]
    positivity
  have he : Axial.s (Axial.timeX t) = Axial.timeX t * (1+Axial.r (Axial.timeX t)) := by
    unfold Axial.s Axial.u Axial.r
    ring
  rw [targetCap,he,q3,Axial.u]
  field_simp
  unfold Axial.r
  ring

theorem Narrow.capSlope (h : Narrow ρ k τ) :
    Tendsto (fun n => (targetCap (τ n)-2)/τ n) atTop (𝓝 (-3)) := by
  have hc := h.last.cOne h.time
  have hh := ((h.last.x h.time).neg.mul ((hc.const_mul 4).add_const 2)).div
    (hc.const_add 1) (by norm_num)
  rw [show -(1:ℝ)*(4*1+2)/(1+1) = -3 by norm_num] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [cap_eq (h.pos n),Pi.div_apply]
  ring

theorem Narrow.inverseHot (h : Narrow ρ k τ) :
    Tendsto (fun n => (τ n)^2/clockVar (ρ n) (τ n) k) atTop (𝓝 (1/12)) := by
  have hv := (h.hotVar h.last).inv₀ (by norm_num)
  simpa only [inv_div,one_pow,mul_one,one_div] using hv

theorem Narrow.inverseCold (h : Narrow ρ k τ) (hi : i ≠ k) :
    Tendsto (fun n => τ n/clockVar (ρ n) (τ n) i) atTop (𝓝 (1/6)) := by
  have hv := (h.coldVar h.last hi).inv₀ (by norm_num)
  simpa only [inv_div,mul_one,one_div] using hv

theorem Narrow.hotExcess (h : Narrow ρ k τ) :
    Tendsto (fun n => (τ n)^2*excess (ρ n) (τ n) k) atTop (𝓝 (1/12)) := by
  have hh := h.hotInfo.sub h.inverseHot
  rw [show (1:ℝ)/6-1/12 = 1/12 by norm_num] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold excess
  ring

theorem Narrow.coldExcess (h : Narrow ρ k τ) (hi : i ≠ k) :
    Tendsto (fun n => τ n*excess (ρ n) (τ n) i) atTop (𝓝 (1/4)) := by
  have hh := (h.coldInfo hi).sub (h.inverseCold hi)
  rw [show (5:ℝ)/12-1/6 = 1/4 by norm_num] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold excess
  ring

theorem Narrow.singular_limit (h : Narrow ρ k τ) :
    Tendsto (fun n => singular (ρ n) k (τ n)) atTop (𝓝 (-421/24000)) := by
  have hh := (h.inverseHot.const_sub (21/320:ℝ)).add
    (((scaleSlope.comp h.time).const_mul (1/2000:ℝ)).mul h.hotInfo)
  rw [show (21:ℝ)/320-1/12+1/2000*2*(1/6) = -421/24000 by norm_num] at hh
  exact hh

theorem Narrow.ordinary_limit (h : Narrow ρ k τ) (v : Slopes ρ k τ τ 1)
    (hi : i ≠ k) (hj : j ≠ k) :
    Tendsto (fun n => ordinary (ρ n) k i j (τ n)) atTop (𝓝 (-7/300)) := by
  have ha := (((v.hA.add (v.cA i hi)).add (v.cA j hj)).sub h.capSlope).add_const
    (1/4+237/200:ℝ)
  have hh := (ha.add (h.hotExcess.const_mul (5/2:ℝ))).add
    (((h.coldExcess hi).add (h.coldExcess hj)).const_mul 2)
  rw [show (-13:ℝ)/6*1+ -7/4*1+ -7/4*1- -3+(1/4+237/200)+
    5/2*(1/12)+2*(1/4+1/4) = -7/300 by norm_num] at hh
  exact hh

#print axioms Narrow.singular_limit
#print axioms Narrow.ordinary_limit

end Early

end Dual

end
end Landau.Sharp
