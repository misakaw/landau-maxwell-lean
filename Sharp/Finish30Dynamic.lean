module
public import Sharp.Lagoon30Terms
public import Sharp.Basin30System
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Closure
variable {d : ℕ}

open Basin (normX normN normE normF normX_ode normN_ode normX_normN_differentiableAt
  normE_normF_differentiableAt pZ_hasDerivAt pC_hasDerivAt)
open Lagoon (System weight first second)
open Facet (pZ pZd pC pCd)
variable {j t : ℝ}

theorem normE_residual (hj : 0 ≤ j) (hj' : j ≤ 1/3) (ht : t ∈ Ioc (0:ℝ) (103/1000)) :
    weight j t * deriv (normE j) t + normE j t = first j * t^3 := by
  have hx := (normX_normN_differentiableAt hj hj' ht.1.le ht.2).1
  have he := hx.hasDerivAt.sub ((hasDerivAt_id' t).mul (pZ_hasDerivAt j t))
  change HasDerivAt (normE j) (deriv (normX j) t - (1*pZ j t+t*pZd j t)) t at he
  have h := normX_ode hj hj' ht.1.le ht.2
  change weight j t * deriv (normX j) t = Basin.u j t at h
  rw [he.deriv, mul_sub, h]
  unfold normE normX pZ pZd weight first
  ring

theorem normF_residual (hj : 0 ≤ j) (hj' : j ≤ 1/3) (ht : t ∈ Ioc (0:ℝ) (103/1000)) :
    weight j t * deriv (normF j) t + 2*(1+j)*normF j t =
      2*normE j t + second j * t^4 := by
  have hn := (normX_normN_differentiableAt hj hj' ht.1.le ht.2).2
  have hf := hn.hasDerivAt.sub (((hasDerivAt_id' t).pow 2).mul (pC_hasDerivAt j t))
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hf
  change HasDerivAt (normF j) (deriv (normN j) t - (2*t*pC j t+t^2*pCd j t)) t at hf
  have h := normN_ode hj hj' ht.1.le ht.2
  change weight j t * deriv (normN j) t = 2*(normX j t-(1+j)*normN j t) at h
  rw [hf.deriv, mul_sub, h]
  unfold normF normE pZ pC pCd weight second
  ring

/-- Numerator equations, valid down to the zero initial values;
no derivative of a singular quotient at zero is necessary. -/
theorem norm_system (j : ℝ) (hj : 0 ≤ j) (hj' : j ≤ 1/3) :
    System j (normE j) (normF j) where
  initE := Basin.normE_zero j
  initF := Basin.normF_zero j
  diffE := fun _ ht => (normE_normF_differentiableAt hj hj' ht.1 ht.2).1
  diffF := fun _ ht => (normE_normF_differentiableAt hj hj' ht.1 ht.2).2
  eqE := fun _ ht => normE_residual hj hj' ht
  eqF := fun _ ht => normF_residual hj hj' ht

#print axioms norm_system

end Closure
end
end Landau.Sharp
