module
public import Sharp.Beryl29Joint
public import Sharp.Trace29WaveMethod
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Beryl
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Vista (Strip)
open Landau.Paper Landau.Paper.TwoBeamAudit

/-- The determinacy and weak-convergence condition of the joint criterion
is automatic. The two remaining inputs are the labelwise joint limit
and the positive-parameter estimates on the diagonal vertices. -/
theorem of_endpoints [NeZero d] (hd : 4 ≤ d)
    (hi : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∀ x, Limit k x T δ)
    (hp : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → Keel.Corners k T δ) :
    allTimes d = (d:ℝ≥0∞)+1 :=
  of_joint hd (Pearl.method_of_one_exp d) hi hp

#print axioms Pearl.method_of_one_exp
#print axioms of_endpoints

end Beryl
end
end Landau.Sharp
