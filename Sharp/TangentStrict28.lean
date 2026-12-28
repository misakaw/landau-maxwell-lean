module
public import Sharp.TangentGap28
public import Sharp.MovingAnnulus28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin q → ℝ≥0 → Ω → ℝ}

theorem strict_of_formula (hq : 0 < q) (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i w t => B i t w) P) (hf : EntropyFormula P B) :
    Moving.StrictOrder (q+1) := by
  intro j c hc M
  obtain ⟨β,hβ,hu⟩ := finite_gap hq hc M
  refine ⟨β/2,by positivity,?_⟩
  intro θ hθ v hv
  linarith only [(increment_bound hq hB hi hf hc hθ j v).trans (hu θ hθ j v hv)]

#print axioms strict_of_formula

end Tangent

end
end Landau.Sharp
