module
public import Sharp.ShadowLaw29Affine
public import Sharp.Increment29Driver
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ShadowLaw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Tangent (base side)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {n N : ℕ}
    {r s t b l h θ : ℝ} {x u z v : Space (q+1)}
open Increment (turn heat drivers)
open Tangent (dot angular)
variable {y : Axis (q+1) → ℝ}

theorem beta_eq (q : ℕ) : beta (q+1) = 1/q := by rw [beta,Tangent.order_eq]

theorem base_eq (hq : 0 < q) : base q = 1+beta (q+1) := by
  rw [Tangent.base,beta_eq,add_div,div_self (by positivity)]

theorem base_cold (q : ℕ) :
    Real.sqrt (2/q) * Real.sqrt (base q) =
      coldScale q * Real.sqrt (beta (q+1)) := by
  rw [coldScale,beta_eq,← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by
    unfold Tangent.base; positivity)]
  congr 1
  ring

theorem root_four : Real.sqrt 4 = 2 := by
  rw [show (4:ℝ) = 2^2 from by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem cold_hot (q : ℕ) :
    Real.sqrt (2/q) * coldScale q =
      hotScale q * Real.sqrt (beta (q+1)) := by
  rw [coldScale,hotScale,beta_eq,← Real.sqrt_mul (by positivity),
    show (2/(q:ℝ))*(2*base q)=4*(base q*(1/q)) by ring,
    Real.sqrt_mul (by norm_num),Real.sqrt_mul (show 0 ≤ base q by unfold Tangent.base; positivity),
    mul_assoc,root_four]

theorem bath_rate (hq : 0 < q) (l r : ℝ) :
    Real.sqrt (2*Tangent.axial q (2*l) r) =
      hotScale q * Real.sqrt (2*r+l/(1+beta (q+1))) := by
  rw [← base_eq hq,hotScale]
  have hv := Tangent.base_pos hq
  rw [mul_assoc,← Real.sqrt_mul hv.le]
  have he : (2:ℝ) = Real.sqrt 4 := root_four.symm
  conv_rhs => lhs; rw [he]
  rw [← Real.sqrt_mul (by norm_num),Tangent.axial]
  congr 1
  field_simp
  ring

theorem axis_null (k : Fin (q+1)) (y : Axis (q+1) → ℝ) :
    dot (angular k k) y = 0 := by
  have h : angular k k = 0 := by funext a; cases a <;> simp [angular]
  simp [h,Tangent.dot]

def spin (k : Fin (q+1)) (y : Axis (q+1) → ℝ) : Space (q+1) :=
  fun i => -Real.sqrt (beta (q+1))*dot (angular k i) y

def cart (y : Axis (q+1) → ℝ) : Space (q+1) := fun i => y (.inl i)

theorem spin_null (k : Fin (q+1)) (y : Axis (q+1) → ℝ) : spin k y k = 0 := by
  rw [spin,axis_null,mul_zero]

theorem driver_eq (k : Fin (q+1)) (u : Space (Increment.size (q+1))) :
    drivers k u = Increment.pair (spin k (Increment.expand u)) (cart (Increment.expand u)) := by
  funext i
  cases i with
  | inl i => exact Increment.turn_driver k i u
  | inr i => exact Increment.heat_driver k i u

#print axioms cold_hot
#print axioms bath_rate
#print axioms driver_eq

end ShadowLaw
end
end Landau.Sharp
