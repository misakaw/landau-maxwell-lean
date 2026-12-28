module
public import Sharp.PlaneCert28Strict
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

def hotBar (t : ℝ) := t^4*(31/5-22*t+46*t^2-49*t^3)
def coldBar (t : ℝ) := t^3*(11-40*t+77*t^2-87*t^3)

theorem hotBar_eq (ht : 0 < t) :
    hotBar t = linPbar (chi t) (remainder t) := by
  rw [linPbar,rem_reconstruct ht,hotBar]

theorem coldBar_eq (ht : 0 < t) :
    coldBar t = linQbar (chi t) (remainder t) := by
  rw [linQbar,rem_reconstruct ht,coldBar]

theorem hotBar_deriv (ht : 0 < t) :
    HasDerivAt hotBar (linPprime (chi t) (remainder t)) t := by
  rw [linPprime,rem_reconstruct ht]
  have h := hasDerivAt_id' t
  convert (h.pow 4).mul (((((h.const_mul 22).const_sub (31/5)).add
    ((h.pow 2).const_mul 46)).sub ((h.pow 3).const_mul 49))) using 1
  · rfl
  simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem coldBar_deriv (ht : 0 < t) :
    HasDerivAt coldBar (linQprime (chi t) (remainder t)) t := by
  rw [linQprime,rem_reconstruct ht]
  have h := hasDerivAt_id' t
  convert (h.pow 3).mul (((((h.const_mul 40).const_sub 11).add
    ((h.pow 2).const_mul 77)).sub ((h.pow 3).const_mul 87))) using 1
  · rfl
  simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  ring

def StateEquation (p q : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T,
    HasDerivAt p (-4*p t+2*q t+linF (chi t) (remainder t)) t ∧
    HasDerivAt q (-4*q t+2*p t+linG (chi t) (remainder t)) t

#print axioms hotBar_deriv
#print axioms coldBar_deriv

end PlaneAxis

end
end Landau.Sharp
