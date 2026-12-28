module
public import Sharp.BlurTemps28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}


theorem gap (h : 999/1000 ≤ u) (hu : u < 1) :
    hot u + cold u + 49/20 ≤ 3*heat u := by
  have h0 : 0 < u := by linarith
  have hp := sub_pos.mpr hu
  have he : 3*heat u-(hot u+cold u) =
      (3*u+2*u^2+5*u^3)/((1+u)*(1+u^2)) := by
    rw [heat,hot,cold,lag_factor,transverse_factor]
    field_simp
    ring
  rw [add_comm _ (49/20),← le_sub_iff_add_le,he,le_div_iff₀ (by positivity : 0 < (1+u)*(1+u^2))]
  have hs := pow_le_pow_left₀ (by norm_num) h 2
  have hc := pow_le_pow_left₀ (by norm_num) h 3
  linarith only [h,hs,hc,hu,pow_le_one₀ h0.le hu.le (n:=2)]

theorem time_upper (h : 999/1000 ≤ u) (hu : u = Real.exp (-2*t)) (ht : 0 < t) :
    t ≤ 501/1000*scale t := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*t))
      (Real.exp_pos (-2*t)).le
  rw [← Real.exp_add,show 2*t + -2*t = 0 by ring,Real.exp_zero,← hu] at he
  rw [scale,← hu]
  linarith only [he,mul_le_mul_of_nonneg_right h ht.le,ht]

theorem root_cost {R I x y L : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hI : I ≤ x/s) (hR : R ≤ y*s) (hp : x*y ≤ L^2) (hl : 0 ≤ L) :
    Real.sqrt I * Real.sqrt R ≤ L := by
  refine (mul_le_mul (Real.sqrt_le_sqrt hI) (Real.sqrt_le_sqrt hR)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  rw [← Real.sqrt_mul (by positivity : 0 ≤ x/s),show x/s*(y*s) = x*y by field_simp]
  exact (Real.sqrt_le_iff).mpr ⟨hl,hp⟩

#print axioms gap
#print axioms root_cost

end Blur.Plane

end
end Landau.Sharp
