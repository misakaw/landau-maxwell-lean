module
public import Sharp.TriEntropy28Profile
public import Sharp.TriLaw28Log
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

theorem time_law : TimeLaw := by
  intro ρ hρ T _ _ X R ε hε
  exact TriLaw.actual_log_uniform hρ X T (TriPulse.compact_disk R) hε

theorem tagged_limit (h : Admissible q δ η) (hμ : Standard μ)
    (hd : TriPulse.Aligned μ δ η) (ht : TriPulse.instant q ≤ 1/2) :
    Tags q δ η μ (TriPulse.instant q) :=
  TriPulse.tags_of_euler h hμ hd (TriPulse.instant_pos h.clock).le
    (time_law μ hμ _ (TriPulse.instant_pos h.clock) ht)

/-- Convergence of the actual transverse dilation derivative from a cloud
in the residual three-dimensional window. No finite-path differential
inequalities are used here. -/
theorem cloud_convergence (hA : Standard A.start) (ht : 0 < t)
    (hs : Boost.inside t (diffusivity A.start 0)) :
    Tendsto (profile A.p (fun i => identify (Pivot.scale t) (A.z i))
      (Pivot.scale t) (diffusivity A.start 0 / Pivot.scale t) (asym A.start))
      atTop (𝓝 (deriv (Shift.cloudEnergy A 0 t) 1)) :=
  profile_limit time_law hA ht hs

open Landau.Paper.TwoBeamAudit

theorem sharp_of_finite_paths (hp : PathTest) : Twin.bestConstant 3 = 4 :=
  sharp_of_paths time_law hp

#print axioms time_law
#print axioms tagged_limit
#print axioms cloud_convergence
#print axioms sharp_of_finite_paths

end TriEntropy
end
end Landau.Sharp
