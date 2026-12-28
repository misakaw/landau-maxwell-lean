module
public import Sharp.PeakJoint28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


/-- All coordinates are bounded even at zero mass. -/
theorem valid_compact (m d : ℕ) : IsCompact {x : Point m d | Valid x} := by
  rw [isCompact_iff_isSeqCompact]
  exact fun {_} h => valid_subsequence h

variable [NeZero d]

theorem continuous_values (hd : 2 ≤ d) (m : ℕ) :
    ContinuousOn (fun p : Point m d × ℝ => value p.1 p.2)
      {p | Approachable p.1 ∧ 0 < p.2} := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_seq_tendsto.2
  intro u hu
  have h := (continuous_subtypeVal.tendsto p).comp hu
  exact joint hd (X := fun n => (u n).val.1) (τ := fun n => (u n).val.2)
    (fun n => (u n).property.1) p.property.2 (fun n => (u n).property.2) ((continuous_fst.tendsto _).comp h)
    ((continuous_snd.tendsto _).comp h)

#print axioms valid_compact
#print axioms continuous_values

end Peak

end
end Landau.Sharp
