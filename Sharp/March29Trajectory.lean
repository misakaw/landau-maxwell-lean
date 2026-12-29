module
public import Sharp.March29Solve
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March

open MeasureTheory
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k D t : ℝ} {A : ℝ → E →L[ℝ] E} {x : E}

variable [CompleteSpace E]

/-- A choice is only used for notation. Every solution with this initial
value gives the same terminal limit in the approximation theorem. -/
def trajectory (A : ℝ → E →L[ℝ] E) (x : E) : ℝ → E := by
  classical
  exact if ha : ContinuousOn A (Icc 0 1) then (solve_linear ha x).choose else fun _ => x

theorem trajectory_spec (ha : ContinuousOn A (Icc 0 1)) (x : E) :
    Continuous (trajectory A x) ∧ trajectory A x 0 = x ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (trajectory A x) (A t (trajectory A x t)) t := by
  simp only [trajectory,dite_eq_left ha]
  exact (solve_linear ha x).choose_spec

#print axioms trajectory_spec

end March
end
end Landau.Sharp
