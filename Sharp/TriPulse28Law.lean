module
public import Sharp.TriPulse28Mixture
public import Sharp.TriPulse28Bell
public import Sharp.TriPulse28Levy
public import Sharp.TriEntropy28Weak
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

open Arc (clock lost clock_start clock_end clock_range lost_range)
open TriMoment.Angular (jumps spin)
variable {N i : ℕ}

open TriEntropy
variable {μ : Measure V}

theorem tree_prob (ha : Admissible q δ η) (hn : 0 < N) (X : V) :
    IsProbabilityMeasure (treeMeasure q δ η N X) :=
  prob (ha.proper hn) _

theorem tree_transform (ha : Admissible q δ η) (hn : 0 < N) (X k : V) :
    transform (treeMeasure q δ η N X) k = tree q δ η N N X 0 k := by
  rw [treeMeasure,treeDensity,mixture_transform (ha.proper hn),tree,mean_decode]
  exact Finset.sum_congr rfl fun j _ => by
    rw [bell,cov_end hn,mean_end]
    rfl

theorem weak_of_char (ha : Admissible q δ η) (hμ : Standard μ) (ht : 0 ≤ t) (X : V)
    (hc : ∀ k : V, Tendsto (fun N => tree q δ η N N X 0 k)
      atTop (𝓝 (TriLaw.characteristic μ X k t))) :
    TriEntropy.Weak q δ η X (tagLaw μ X 1 t) := by
  intro φ hφ hs
  refine transform_tendsto (fun N => treeMeasure q δ η N X) (tagLaw μ X 1 t)
    (fun _ hn => tree_prob ha hn X)
    ((HighLaw28.tagLaw_linear (by decide) μ X hμ).prob t ht) ?_ φ hφ hs
  intro k
  exact (hc k).congr' ((eventually_gt_atTop (0:ℕ)).mono (fun _ hn => (tree_transform ha hn X k).symm))

#print axioms tree_transform
#print axioms weak_of_char

end TriPulse
end
end Landau.Sharp
