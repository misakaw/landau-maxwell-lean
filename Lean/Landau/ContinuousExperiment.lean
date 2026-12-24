module

public import Landau.CommonVersion
public import Landau.ContinuousVersion

@[expose] public section

/-! The common probability space is constructed, not postulated. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


/-- All the models, and in particular their driving noises, may be
realized by continuous paths on one probability space. -/
theorem exists_continuous_experiment (d : ℕ) [NeZero d] :
    ∃ E : Experiment d, E.ContinuousPaths := by
  obtain ⟨E⟩ := nonempty_experiment (d := d)
  apply E.continuous_of_versions
  intro M i
  exact exists_continuous_version (E.scalar M i) (E.scalar_meas M i) (E.scalar_bound M i)

end
end Landau.Velocity.Walk
