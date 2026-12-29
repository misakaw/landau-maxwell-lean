module
public import Sharp.TriEntropy28Invariant
public import Sharp.TriEntropy28RestFrame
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

/-- The moving diagonal frame can be removed at every point by an actual
change of variables with its Jacobian. This also transforms the derivatives
of all the input paths in a neighborhood, as required by the integral rule. -/
theorem differential_of_rest (hd : RestDerivative) : Differential := by
  intro n w M C P Y V H D u h
  have hr := hd (h.mono fun _ hr => hr.move u)
  simp only [movingCov_base,movingVec_base] at hr
  apply hr.congr_of_eventuallyEq
  filter_upwards [h] with r h'
  exact (h'.proper.change_action (comoving_positive M u r) (Y r) (H r)).symm

theorem rest_iff : RestDerivative ↔ Differential :=
  ⟨differential_of_rest,fun h _ _ _ _ _ _ _ _ _ hf => h hf⟩

#print axioms differential_of_rest
#print axioms rest_iff

end TriEntropy
end
end Landau.Sharp
