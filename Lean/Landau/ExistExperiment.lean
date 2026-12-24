module

public import Landau.ProcessLimit
public import Landau.Experiment

@[expose] public section

/-! Construct a joint realization of the finite-dimensional limits of the
recorded approximations. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {d : ℕ} [NeZero d]

theorem nonempty_experiment : Nonempty (Experiment d) := by
  have hX : ∀ n : ℕ, ∀ p : Tag d, Measurable (fun w => record n w p) := by
    intro n p
    change Measurable (fun w => p.1.approx n p.2.1 w p.2.2)
    exact (measurable_pi_apply p.2.2).comp (p.1.past n p.2.1).meas
  have h2 : ∀ p : Tag d, ∃ C : ℝ, ∀ᶠ n in refineNat,
      Integrable (fun w => record n w p ^ 2) (toss d) ∧
      (∫ w, record n w p ^ 2 ∂toss d) ≤ C := by
    intro p
    exact p.1.sample_bound p.2.1 p.2.2
  obtain ⟨Q, hQ, hlim⟩ :=
    exists_process_limit (P := toss d) (X := record (d := d)) hX h2
  exact @Experiment.of_marginals d ‹NeZero d› Q hQ hlim

end
end Landau.Velocity.Walk
