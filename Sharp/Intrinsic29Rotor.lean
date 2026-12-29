module
public import Sharp.Intrinsic29Increment
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic

variable {α θ p j H S : ℝ}

def turnHot (p H α : ℝ) :=
  p/2 * (exprel H-Real.exp H*(Real.sinc (α/2))^2)

def turnCold (j S p H : ℝ) :=
  j*S*p/2*exprel (j*H)

def turnPlane (j S p H α : ℝ) :=
  -(S*p/2)*Real.exp (j*H)*(Real.sinc (α/2))^2

theorem turnHot_eq (ht : 2*H = θ^2*S*p) (ha : α^2 = 2*H) :
    Real.exp H*Real.cos α = 1+θ^2*S*turnHot p H α := by
  have hh : θ^2*S*(p/2) = H := by rw [← mul_div_assoc,← ht];ring
  rw [cos_eq ha,turnHot,← mul_assoc _ (p/2),hh]
  linear_combination -(exp_sub H)

theorem turnCold_eq (ht : 2*H = θ^2*S*p) (j : ℝ) :
    Real.exp (j*H) = 1+θ^2*turnCold j S p H := by
  have hh : θ^2*(j*S*p/2) = j*H := by linear_combination -j/2*ht
  rw [turnCold,← mul_assoc,hh,exp_sub]
  ring

theorem turnPlane_eq (ht : 2*H = θ^2*S*p) (ha : α^2 = 2*H) (j : ℝ) :
    Real.exp (j*H)*(Real.cos α-1) = θ^2*turnPlane j S p H α := by
  rw [cos_eq ha,turnPlane]
  linear_combination -1/2*Real.exp (j*H)*(Real.sinc (α/2))^2*ht

theorem turnHot_at (p : ℝ) : turnHot p 0 0 = 0 := by simp [turnHot]
theorem turnCold_at (j S p : ℝ) : turnCold j S p 0 = j*S*p/2 := by simp [turnCold]
theorem turnPlane_at (j S p : ℝ) : turnPlane j S p 0 0 = -(S*p/2) := by simp [turnPlane]

theorem turn_cancel (j S p : ℝ) :
    turnCold j S p 0 + j*turnPlane j S p 0 0 = 0 := by
  rw [turnCold_at,turnPlane_at]
  ring

#print axioms turnHot_eq
#print axioms turnCold_eq
#print axioms turnPlane_eq
#print axioms turn_cancel

end Intrinsic
end
end Landau.Sharp
