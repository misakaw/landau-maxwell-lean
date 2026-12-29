module
public import Sharp.ScoreChart29Endpoint
public import Sharp.Trace29Center
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Vista (Strip spreadAt coldAt)
variable {q : ℕ} {k : Fin (q+1)} {x : Space (q+1)} {T δ r : ℝ}

/-- All probability inputs of the endpoint reduction come from the
constructed Brownian law. Only a finite-dimensional regression estimate
over the given frame laws is left. -/
theorem brownian (hu : Strip (q+1) T δ r)
    (h : ∀ μ : Measure (FrameLaw.Frame k), IsProbabilityMeasure μ → FrameLaw.Axes T μ →
      Estimates (spreadAt δ T k x) T μ (coldAt δ T k x)) :
    Beryl.Limit k x T δ := by
  have hd := hu.dim
  obtain ⟨E⟩ := PinForm.exists_ensemble (q:=q) (by omega)
  exact endpoint E (PinForm.centered_from_brownian E) hu h

#print axioms brownian

end ScoreChart
end
end Landau.Sharp
