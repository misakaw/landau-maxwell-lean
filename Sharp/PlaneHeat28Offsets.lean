module
public import Sharp.PlaneHeat28Spin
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


theorem Domain.axis_prices (hd : Domain p x y) :
    x*Blur.Plane.hot p = p+hotOffset p ∧
    x*Blur.Plane.cold p = p+coldOffset p x := by
  have hp := hd.p_range.1
  have hx := hd.1
  have he : 1-p^2 = x*(1+p) := by rw [hd.2.2.1];ring
  have he' : 1-p^4 = x*(1+p)*(1+p^2) := by rw [hd.2.2.1];ring
  rw [Blur.Plane.hot,Blur.Plane.cold,Blur.Plane.lag,Blur.Plane.transverse,
    he,he',hotOffset,coldOffset,hotDrift,coldDrift]
  constructor
  · field_simp
    ring
  field_simp
  rw [hd.2.2.1]
  ring

theorem Domain.hot_exact (hd : Domain p x y) :
    (1-x*y)*capP x+y*(p*(x/2+(x*Blur.Plane.hot p-(2*p-1))^2)) = hotR p x y := by
  have hp := hd.p_range.1
  rw [hd.axis_prices.1,hotR,hotV,amp,capP,hotOffset,hotDrift]
  field_simp
  ring

theorem Domain.cold_exact (hd : Domain p x y) :
    (1-x*y)*capQ x+y*(p*(x/2+(x*Blur.Plane.cold p-(2*p-1))^2)) = x*coldR p x y := by
  have hp := hd.p_range.1
  rw [hd.axis_prices.2,coldR,coldV,amp,capQ,coldOffset,coldDrift]
  field_simp
  rw [hd.2.2.1]
  ring

theorem two_residuals (ht : 0 < t) (hu : chi t ≤ 1/5) (hb : Compared t)
    (hd : Domain (u t) (scale t) y) :
    (1-scale t*y)*reference 0 t + scale t*y*Blur.rotationCost t (Blur.Plane.hot (u t)) ≤
      hotR (u t) (scale t) y ∧
    (1-scale t*y)*reference 1 t + scale t*y*Blur.rotationCost t (Blur.Plane.cold (u t)) ≤
      scale t*coldR (u t) (scale t) y := by
  obtain ⟨h₁,h₂⟩ := caps ht hb
  have hz : 0 ≤ 1-scale t*y := hd.amp_range.1
  have hy := hd.2.2.2.1
  have hh := mul_le_mul_of_nonneg_left (h₁.trans (capP_bound ht hu)) hz
  have hc := mul_le_mul_of_nonneg_left (h₂.trans (capQ_bound ht hu)) hz
  constructor
  · rw [← hd.hot_exact,mul_assoc (scale t) y,mul_left_comm (scale t) y]
    exact add_le_add hh (mul_le_mul_of_nonneg_left (spin_le ht _) hy)
  rw [← hd.cold_exact,mul_assoc (scale t) y,mul_left_comm (scale t) y]
  exact add_le_add hc (mul_le_mul_of_nonneg_left (spin_le ht _) hy)

#print axioms two_residuals

end PlaneHeat

end
end Landau.Sharp
