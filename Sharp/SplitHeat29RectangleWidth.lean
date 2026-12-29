module
public import Sharp.SplitHeat29RectanglePower
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

open Chord

theorem angular (hd : 2 ≤ d) (t : ℝ) :
    angularWidth d t =
      (1-scale t)^2*decay (beta d) t*(1-decay (beta d) t)/(beta d) := by
  have hq := order_pos hd
  have h : Real.exp (-(damp d)*t) = (1-scale t)^2*decay (beta d) t := by
    rw [scale,sub_sub_cancel,decay,sq,← Real.exp_add,← Real.exp_add]
    unfold damp beta
    congr 1
    ring
  have e : thermalFactor d t = Real.exp (-(damp d)*t)*decay (beta d) t := by
    rw [thermalFactor,speed hd,decay,← Real.exp_add]
    unfold damp beta
    congr 1
    ring
  rw [angularWidth,e,h]
  unfold beta
  field_simp

theorem drift (hd : 2 ≤ d) (t : ℝ) :
    driftWidth d t = (1-scale t)*(1-decay (1+2*beta d) t)/(1+2*beta d) := by
  have e : thermalFactor d t = Real.exp (-2*t)*decay (1+2*beta d) t := by
    rw [thermalFactor,speed hd,decay,← Real.exp_add]
    congr 1
    ring
  rw [driftWidth_eq,e,scale,sub_sub_cancel,show (2:ℝ)/order d=2*beta d by unfold beta;ring]
  ring

theorem main_width (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/3) :
    driftWidth d t ^ 2 ≤ scale t * angularWidth d t := by
  have hd' : 2 ≤ d := by omega
  have hj := small hd
  have hs := positive ht
  have hu := remaining t
  have hp := hj.1
  have hf := mul_le_mul hj.2 hy hs.le (by norm_num)
  have hD : driftWidth d t ≤ (1-scale t)*scale t*(1-beta d*scale t) := by
    rw [drift hd',div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (quadratic ht (Ioc_subset_Icc_self hj)) hu.le]
  have h₀ := add_nonneg (angular_nonneg hd' ht.le) (angular_gap hd' ht.le).1
  have hd₀ : 0 ≤ driftWidth d t := by linarith only [h₀]
  have h₁ : beta d*scale t ≤ 1-decay (beta d) t := by
    linarith only [power_small (j:=beta d) ht ⟨hp.le,by linarith only [hj.2]⟩]
  have h₂ : (1-beta d*scale t)^2 ≤ decay (beta d) t := by
    have hh := mul_nonneg (mul_pos hp hs).le
      (show 0 ≤ 1/2-beta d*scale t by linarith only [hf])
    linarith only [hh,decay_lower ht hy hp.le]
  apply le_trans (pow_le_pow_left₀ hd₀ hD 2)
  rw [angular hd',← mul_div_assoc,le_div_iff₀ hp]
  have he : 0 < decay (beta d) t := Real.exp_pos _
  calc
    _ = scale t*(1-scale t)^2*((1-beta d*scale t)^2*(beta d*scale t)) := by ring
    _ ≤ scale t*(1-scale t)^2*(decay (beta d) t*(1-decay (beta d) t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ (mul_pos hp hs).le he.le) (by positivity)
    _ = _ := by ring

#print axioms main_width

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
