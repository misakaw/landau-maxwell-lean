module
public import Sharp.TriEntropy28Moving
public import Sharp.TriBayes28FrameAction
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

open TriMoment TriMoment.Rotation
variable {C P : ℝ → Fin n → TriGauss.Mat} {Y V H D : ℝ → Fin n → Point3}
variable {M : Point3} {r u : ℝ}

theorem differential : Differential := differential_of_rest (@TriBayes.raw_differential)

/-- All six input paths are in the original coordinates. The right-hand
side uses their velocities relative to the moving diagonal frame. -/
theorem action_derivative (h : ∀ᶠ r in 𝓝 u, FrameAt w M C P Y V H D r) :
    HasDerivAt (fun z => action w (C z) (Y z) (H z))
      (action w (C u) (Y u) (D u) + feedback w (C u) (Y u) (H u) (V u) (P u)) u :=
  differential h

#print axioms differential
#print axioms action_derivative

end TriEntropy
end
end Landau.Sharp
