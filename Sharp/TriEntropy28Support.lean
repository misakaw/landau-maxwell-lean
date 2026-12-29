module
public import Sharp.TriEntropy28Transport
public import Sharp.TriBayes28AllTerms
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

variable {C : Fin n → TriGauss.Mat} {V : Fin n → Point3} {K : ℝ}

theorem Proper.point (h : Proper w C) (Y V : Fin n → Point3) :
    Mean volume (action w C Y V) (firstTerm3 w (kernel C Y) V (field C Y)) :=
  ⟨Bayes.Regular.point_integrable3 (h.regular Y) V,rfl⟩

/-- A supporting line uniform over mixtures whose relative mean velocities
have a common quadratic bound in every component. -/
theorem Proper.support (h : Proper w C) (hK : Capped C V K) (Y : Fin n → Point3) (t : ℝ) :
    entropy w C Y + t*action w C Y V - K*t^2 ≤ entropy w C (translated Y V t) := by
  have hA : Mean volume (entropy w C Y) (entropyIntegrand (law w C Y)) :=
    ⟨h.entropy_integrable Y,rfl⟩
  have hm : Mean volume 1 (law w C Y) := ⟨h.integrable Y,h.integral Y⟩
  have hx := (hA.add (((h.drift_zero Y V).add (h.point Y V)).scale t)).sub (hm.scale (t^2*K))
  have hy := h.transport Y V t
  have hh := integral_mono hx.integrable hy.integrable (fun X => h.minorant hK Y X t)
  rw [hx.value,hy.value] at hh
  linarith only [hh]

#print axioms Proper.support

end TriEntropy
end
end Landau.Sharp
