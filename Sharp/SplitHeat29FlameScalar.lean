module
public import Sharp.SplitHeat29FlameTray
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
variable {y w n I V T P : ℝ}

theorem extract (hy : 0 < y) (hn : 0 < n)
    (h : ∀ a b : ℝ, 0 ≤ I+2*b+b^2*V+2*a*b*(T*(1-y))*(y*(n*w)) -
      a*P+a^2*(T/2)*(y*(n*w))) :
    P ≤ (n*y^2*I)*y/4-y/4+V/(16*n*y)+(2-y*(1-y))*T*w/y^2 := by
  let a := 4/(n*y^3)
  let b := -1/(2*n*y^2)
  have ha : 0 < a := by unfold a; positivity
  apply (mul_le_mul_iff_right₀ ha).mp
  have he : a*((n*y^2*I)*y/4-y/4+V/(16*n*y)+(2-y*(1-y))*T*w/y^2) =
      I+2*b+b^2*V+2*a*b*(T*(1-y))*(y*(n*w))+a^2*(T/2)*(y*(n*w)) := by
    unfold a b
    field_simp
    ring
  rw [he]
  linarith only [h a b]

theorem time_factor (hy : 0 < y) (hx : y ≤ 1/10) (ht : T ≤ y*(2+y+y^2)/4) :
    (2-y*(1-y))*T ≤ y*(1+y/10) := by
  have h₁ : 0 ≤ 2-y*(1-y) := by linarith only [hx,sq_nonneg y]
  have h₂ : 2-y*(1-y) ≤ 2-9*y/10 := by
    linarith only [mul_nonneg hy.le (sub_nonneg.mpr hx)]
  have h₃ : T ≤ y*(2+11*y/10)/4 := by
    linarith only [ht,mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hx)]
  linarith only [mul_le_mul_of_nonneg_left h₃ h₁,
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ y*(2+11*y/10) by positivity),pow_pos hy 3]

theorem charge_limit (hy : 0 < y) (hx : y ≤ 1/10) (hn : 0 < n)
    (hw : 0 ≤ w) (hw' : 8*w ≤ y^2)
    (hi : n*y^2*I ≤ 1+4*y/15) (hv : V ≤ n*y^2*(2-3*y/5))
    (ht : T ≤ y*(2+y+y^2)/4)
    (h : P ≤ (n*y^2*I)*y/4-y/4+V/(16*n*y)+(2-y*(1-y))*T*w/y^2) :
    P ≤ y/4+2*w/5 := by
  have h₁ : V/(16*n*y) ≤ y*(2-3*y/5)/16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hv]
  have h₂ : (2-y*(1-y))*T*w/y^2 ≤ (1+y/10)*w/y := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (time_factor hy hx ht) hw]
  have h₃ : (1+y/10)*w/y ≤ y/8-3*y^2/80+2*w/5 := by
    rw [div_le_iff₀ hy]
    linarith only [mul_nonneg (show 0 ≤ 1-3*y/10 by linarith only [hx])
      (sub_nonneg.mpr hw')]
  linarith only [mul_le_mul_of_nonneg_right hi hy.le,h,h₁,h₂,h₃,sq_nonneg y]

#print axioms extract
#print axioms charge_limit

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
