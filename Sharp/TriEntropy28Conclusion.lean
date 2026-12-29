module
public import Sharp.TriEntropy28Time
public import Sharp.TriEntropy28Select
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}


/-- Reduction to three finite Gaussian theorems. The time law in
this reduction is that of the actual angular diffusion. -/
theorem facing_of_finite_calculus (hd : Differential) (hm : Moments)
    (ht : UniformTaylor) : FacingTest :=
  facing_of_gaussians time_law hd hm ht

open Landau.Paper.TwoBeamAudit

theorem sharp_of_finite_calculus (hd : Differential) (hm : Moments) (ht : UniformTaylor) :
    Twin.bestConstant 3 = 4 :=
  sharp_of_facing (facing_of_finite_calculus hd hm ht)

#print axioms facing_of_finite_calculus
#print axioms sharp_of_finite_calculus

end TriEntropy
end
end Landau.Sharp
