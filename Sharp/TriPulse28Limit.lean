module
public import Sharp.TriPulse28Compare
public import Sharp.TriPulse28Law
public import Sharp.TriPulse28Iterate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

open TriEntropy
variable {μ : Measure V}

theorem tags_of_euler (ha : Admissible q δ η) (hμ : Standard μ)
    (hd : Aligned μ δ η) (ht : 0 ≤ instant q)
    (he : ∀ X R, Euler μ X (instant q) R) :
    Tags q δ η μ (instant q) := by
  intro X
  apply weak_of_char ha hμ ht X
  intro k
  exact tree_limit ha.band ha.deficit ha.split (characteristic_first μ X)
    (consistency hμ hd (he X (r2 k))) k (le_refl (r2 k))

theorem action_of_euler (ha : Admissible q δ η) (hμ : Standard μ)
    (hd : Aligned μ δ η) (ht : 0 < instant q) (ht' : instant q ≤ 1/2)
    (he : ∀ X R, Euler μ X (instant q) R) (v : Tag) :
    Tendsto (fun N => treeAction q δ η N v) atTop
      (𝓝 (deriv (Shift.dilation μ 0 (instant q) (v.launch (Estimates.width q))) 1)) :=
  ha.action_of_tags (tags_of_euler ha hμ hd ht.le he) hμ ht ht' v

#print axioms tags_of_euler
#print axioms action_of_euler

end TriPulse
end
end Landau.Sharp
