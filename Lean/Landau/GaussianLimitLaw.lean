module

public import Landau.GaussianCoordinates

@[expose] public section

/-! Identification of the frozen law as a centered Gaussian with the
announced covariance, in a principal frame. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]

open ProbabilityTheory

variable [NeZero d] {E : Experiment d} {A : Cloud ι d}

theorem Cloud.frozen_law (hc : E.ContinuousPaths) (hs : Standard A.start) (hd : 2 ≤ d)
    (hl : ¬ Collinear ℝ (Set.range A.z)) (i : ι) :
    LinearNormal (localLaw A.start (A.z i) 0) (fun b => physicalK A.start b 0 (A.z i)) := by
  intro L
  rw [← local_law E]
  simpa only [sub_zero,one_mul] using E.linear_gaussian (E.path_meas _ _)
    (fun b => physicalK A.start b 0 (A.z i)) le_rfl zero_le_one
    (Cloud.linear_limit hc hs hd hl i zero_le_one) L

def FrozenGaussian (μ : Measure (Space d)) (z : Space d) : Prop :=
  IsGaussian (localLaw μ z 0) ∧ (∀ i, firstMoment (localLaw μ z 0) i = 0) ∧
    ∀ i j, rawMoment (localLaw μ z 0) i j =
      2 * (tensor z i j + if i = j then diffusivity μ i else 0)

theorem Cloud.frozen_gaussian (hc : E.ContinuousPaths) (hs : Standard A.start)
    (hd : 2 ≤ d) (hl : ¬ Collinear ℝ (Set.range A.z)) (i : ι) :
    FrozenGaussian A.start (A.z i) := by
  have hg := Cloud.frozen_law hc hs hd hl i
  refine ⟨hg.gaussian,hg.centered,fun j k => (hg.cov j k).trans ?_⟩
  simpa only [prescribed_zero] using physicalK_covariance hs hd le_rfl (A.z i) j k

end
end Landau.Velocity.Atom
