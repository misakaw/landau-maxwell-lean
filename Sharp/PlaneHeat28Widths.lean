module
public import Sharp.PlaneHeat28Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneHeat

open PlaneMix PlaneAxis PlaneBox

variable {x y p h₁ h₂ : ℝ}


theorem Domain.factors (hd : Domain p x y) :
    PlaneBox.width p = x*(1+p) ∧
    factor p (amp x y) = x*hotWidth p y ∧
    factor p (-amp x y) = coldWidth p x y ∧
    det p (amp x y) = x*chordD p x y ∧
    1-amp x y*p^3 = x*(1+p+p^2+y*p^3) := by
  rw [hd.2.2.1]
  unfold factor PlaneBox.width det chordD coldWidth hotWidth amp band
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem Domain.rooms (hd : Domain p x y) :
    x * proj p (amp x y) = hotRoom p x y ∧
    x * proj p (-amp x y) = coldRoom p x y := by
  obtain ⟨hw,hc,he,_,_⟩ := hd.factors
  obtain ⟨h₀,h₁,_⟩ := hd.positive
  have hp := hd.p_range.1
  have hx := hd.1
  rw [proj,proj,hotRoom,coldRoom,hw,hc,he]
  constructor <;> field_simp
  ring

theorem rates (ht : 0 < t) (hd : Domain (u t) (scale t) y) :
    scale t * projection (scale t*y) t = hotRoom (u t) (scale t) y ∧
    scale t * projection (2-scale t*y) t = coldRoom (u t) (scale t) y := by
  have h₁ : 1-amp (scale t) y = scale t*y := by unfold amp;ring
  have h₂ : 1- -amp (scale t) y = 2-scale t*y := by unfold amp;ring
  have hh := proj_id ht hd.amp_range.2
  have hc := proj_id ht (show -amp (scale t) y ≤ 1 by linarith only [hd.amp_range.1])
  rw [h₁] at hh
  rw [h₂] at hc
  rw [hh,hc]
  exact hd.rooms

theorem width_pair (t : ℝ) (hd : Domain (u t) (scale t) y) :
    variance (scale t*y) t = (scale t)^2*(1+u t)*hotWidth (u t) y ∧
    variance (2-scale t*y) t = scale t*(1+u t)*coldWidth (u t) (scale t) y ∧
    lower (scale t*y) t * lower (2-scale t*y) t =
      (scale t)^3*chordD (u t) (scale t) y := by
  obtain ⟨hw,hc,he,hD,_⟩ := hd.factors
  have h₁ : 1-amp (scale t) y = scale t*y := by unfold amp;ring
  have h₂ : 1- -amp (scale t) y = 2-scale t*y := by unfold amp;ring
  have hh := var_id t (amp (scale t) y)
  have hm := var_id t (-amp (scale t) y)
  rw [h₁,hw,hc] at hh
  rw [h₂,hw,he] at hm
  refine ⟨hh.trans (by ring),hm,?_⟩
  have ha := band_id t (amp (scale t) y)
  have hb := band_id t (-amp (scale t) y)
  rw [h₁] at ha
  rw [h₂] at hb
  rw [ha,hb,show 1-u t = scale t from rfl]
  unfold det at hD
  linear_combination (scale t)^2*hD

theorem excesses (hd : Domain (u t) (scale t) y) :
    (scale t)^2*excess (scale t*y) t = hotJ (u t) (scale t) y ∧
    (scale t)^2*excess (2-scale t*y) t = scale t*coldJ (u t) (scale t) y := by
  obtain ⟨hh,hc,hD⟩ := width_pair t hd
  have hx := hd.1
  have hp := hd.p_range.1
  obtain ⟨h₀,h₁,hd'⟩ := hd.positive
  have he : M t = scale t*(u t)^3 := by
    rw [PlaneAxis.M,power,show scale t = 1-u t from rfl]
    ring
  have hs : PlaneAxis.s t = scale t := rfl
  have hn : scale t+(1-(2-scale t*y))*M t =
      (scale t)^2*(1+u t+(u t)^2+y*(u t)^3) := by
    rw [he]
    have hh' := hd.factors.2.2.2.2
    unfold amp at hh'
    linear_combination (scale t)*hh'
  have hn' : scale t+(1-scale t*y)*M t =
      scale t*(1+amp (scale t) y*(u t)^3) := by rw [he,amp];ring
  constructor
  · rw [excess,information,hs,hn',hh,hD,hotJ,hotN]
    field_simp
  rw [excess,information,hs,hn,hc,sub_sub_cancel,mul_comm (lower (2-scale t*y) t),
    hD,coldJ,coldN]
  field_simp

#print axioms excesses
#print axioms rates
#print axioms width_pair

end PlaneHeat

end
end Landau.Sharp
