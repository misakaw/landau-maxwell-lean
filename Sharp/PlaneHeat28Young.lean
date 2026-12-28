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


variable {w B R₀ J J₀ V S : ℝ}

theorem root_charge (hx : 0 < x) (hw : 0 < w) (hj : 0 ≤ J)
    (hv : 0 ≤ V) (hr : R₀ ≤ V) :
    x*(Real.sqrt J*Real.sqrt R₀) ≤ w/2*(x^2*J)+V/(2*w) := by
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)) hx.le)
  have h₁ : (Real.sqrt J)^2 = J := Real.sq_sqrt hj
  have h₂ : (Real.sqrt V)^2 = V := Real.sq_sqrt hv
  field_simp
  linarith only [sq_nonneg (x*w*Real.sqrt J-Real.sqrt V),
    congrArg (fun r : ℝ => x^2*w^2*r) h₁,h₂]

/-- Keep the signed Gaussian contribution until after the square-root
estimate. Only the resulting net coefficient must be nonnegative. -/
theorem signed_young (hx : 0 < x) (hw : 0 < w) (hj : 0 ≤ J)
    (hv : 0 ≤ V) (hr : R₀ ≤ V)
    (ho : x*B = p+a) (hh : 0 ≤ w/2-a*y) (hi : x^2*J ≤ J₀) :
    x*(S+(p/x-B)*(x*y*x)*J+Real.sqrt J*Real.sqrt R₀) ≤
      x*S+(w/2-a*y)*J₀+V/(2*w) := by
  have he : x*((p/x-B)*(x*y*x)*J) = -(a*y)*(x^2*J) := by
    rw [show p/x-B = -a/x by field_simp;linarith]
    field_simp
  rw [mul_add,mul_add,he]
  linarith only [root_charge hx hw hj hv hr,mul_le_mul_of_nonneg_left hi hh]

theorem Domain.residual_nonneg (hd : Domain p x y) :
    0 ≤ hotR p x y ∧ 0 ≤ x*coldR p x y := by
  have hp := hd.p_range.1
  have ha := hd.amp_range.1
  have hx := hd.1
  have hy := hd.2.2.2.1
  have h₁ : 0 ≤ 31/20-x := by linarith only [hd.2.1]
  have h₂ : 0 ≤ 11/2-27/4*x := by linarith only [hd.2.1]
  unfold hotR coldR hotV coldV
  exact ⟨by positivity,by positivity⟩

#print axioms signed_young

end PlaneHeat

end
end Landau.Sharp
