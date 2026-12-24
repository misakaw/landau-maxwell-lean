module

public import Landau.ContinuousExperiment
public import Landau.IndependentAxes
public import Landau.Realization

@[expose] public section

/-! All Gaussian noises and their independence properties on the
same probability space as the solution. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable [NeZero d] {μ : Measure (Space d)}

theorem Experiment.driving {E : Experiment d} (hc : E.ContinuousPaths) :
    StandardDrivers E.P E.information E.brown :=
  ⟨E.brown_adapted,E.brown_cont hc,E.brown_zero,E.axis_brownian hc,
    E.direction_brownian hc,E.brown_axes_independent,fun _ _ => E.vectorStep_law,
    fun _ _ => E.vectorStep_indep_history⟩

/-- Equation (26), the law of V and all driving noises, on one space.
The experiment can be chosen before the initial measure. -/
theorem universal_realization (hd : 2 ≤ d) :
    ∃ E : Experiment d, E.ContinuousPaths ∧ StandardDrivers E.P E.information E.brown ∧
      ∀ μ : Measure (Space d), Standard μ → MaxwellRealization E μ := by
  obtain ⟨E,hc⟩ := exists_continuous_experiment d
  have hb := Experiment.driving hc
  exact ⟨E,hc,hb,fun _ hs => Experiment.realizes hc hb hs hd⟩

end
end Landau.Velocity.Walk
