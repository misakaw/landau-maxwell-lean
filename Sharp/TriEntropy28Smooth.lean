module
public import Sharp.TriEntropy28Conclusion
public import Sharp.TriEntropy28Differential
public import Sharp.TriGauss28PosteriorMixedMomentRecord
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

/-- The actual dilation derivative for any finite cloud is reduced
to a uniform second-order estimate on the compact Gaussian family.
The claim has no bound on the number of atoms. -/
theorem tilt_of_uniform (ht : UniformTaylor) (hA : Standard A.start) (hT : 0 < t)
    (hs : Boost.inside t (diffusivity A.start 0)) :
    deriv (Shift.cloudEnergy A 0 t) 1 ≤ Pivot.tilt t (diffusivity A.start 0) := by
  have h := facing_data hA hT hs
  have he := h.control differential moments (strict_width hs)
    (fun i => compact_tests ht h.left h.factor h.window.width _)
  exact Pivot.limit_at_time (cloud_convergence hA hT hs)
    (fun _ e => h.to_paths time_law he e) hT hs

theorem test_of_uniform (ht : UniformTaylor) : FacingTest :=
  fun _ _ _ _ hA _ hT hs => tilt_of_uniform ht hA hT hs

open Landau.Paper.TwoBeamAudit

theorem sharp_of_uniform (ht : UniformTaylor) : Twin.bestConstant 3 = 4 :=
  sharp_of_facing (test_of_uniform ht)

#print axioms differential
#print axioms moments
#print axioms tilt_of_uniform
#print axioms sharp_of_uniform

end TriEntropy
end
end Landau.Sharp
