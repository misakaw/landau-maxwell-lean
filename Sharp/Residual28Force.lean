module
public import Sharp.Reserve28Reduction
public import Sharp.Residual28Rate
public import Sharp.Residual28Tax
public import Sharp.Residual28Angle
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Delta

def forcing (μ : Measure (Space d)) (k : Fin d) (t x c h v κ : ℝ) (i : Fin d) :=
  loss (floor μ k t x h κ) i + tax μ k t x c h v κ i -
    slopeFloor μ k t x c h v κ i

def heatTarget (μ : Measure (Space d)) (t x c h v : ℝ) (i : Fin d) :=
  demand μ t x c h v i / (2*prescribed μ t i)

def heatCost (μ : Measure (Space d)) (k : Fin d) (t x c h v κ : ℝ) (i : Fin d) :=
  2*prescribed μ t i * (heatTarget μ t x c h v i - α μ k t x h κ i)^2

/-- This identity retains the signed correction from the missing
rotations. Only the sum over cold coordinates will be small enough. -/
theorem forcing_eq (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (k : Fin d) (x c h v κ : ℝ) (i : Fin d) :
    forcing μ k t x c h v κ i = heatCost μ k t x c h v κ i +
      spinCost μ k t x c h κ i + missingCost μ k t x c h κ i := by
  rw [forcing,loss,tax,slopeFloor,slopeNum,numerator_eq hd hs k ht,
    heatCost,heatTarget,spin_eq hd hs ht,missingCost,missing_load hd hs,
    half_eq hd hs,load_as hd hs ht k x h κ i]
  exact scalar_identity (1/order d) (prescribed μ t i) (clockVar μ t i) (meanSq μ t i)
    (α μ k t x h κ i) (β k x κ i) (demand μ t x c h v i) c (drift (star k) i)
    (others (floor μ k t x h κ) i) (others (load μ k t x h κ) i)
    (∑ j, star k j i * load μ k t x h κ j) (∑ j, star k j i*clockTemp μ t j)
    (∑ j, (star k j i)^2 * clockTemp μ t j) (matrix_pos hd hs ht i)

#print axioms forcing_eq

end Delta

end Dual

end
end Landau.Sharp
