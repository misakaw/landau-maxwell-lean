module
public import Sharp.ResidualSteps
public import Sharp.Cutoff
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

open Landau.Velocity.Walk

/-- Sufficient transport estimate for the remaining finite-atom tests.
All times and measures refer to the physical flow. This is an additional
condition to be proved, not an assertion of existence of these steps. -/
def TransportTests [NeZero d] (E : Experiment d) : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ → InteriorData μ →
    ∀ τ, NarrowWindow μ τ → scale τ ≤ 13/16 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Y : Ω → Space d) (B : ℝ),
        ResidualSteps P (E.pathLaw μ) Y τ B
          (((d:ℝ)+1)/(Real.exp (2*τ)-1) - varianceTerm (E.pathLaw μ) τ)

theorem sharp_of_transport [NeZero d] (hd : 2 ≤ d)
    (E : Experiment d) (hw : TransportTests E) :
    Twin.bestConstant d = (d:ℝ)+1 := by
  apply (cutoff_iff hd).mpr
  intro μ hs hf hi τ hn hτ
  have := hs.prob
  have ht := hn.1.1.1
  obtain ⟨Ω,m,P,ins,Y,B,hY⟩ := hw μ hs hf hi τ hn hτ
  have h := residual_step_bound (E.velocity_solution hs hd).1 ht hY
  apply (walk_iff E hd hs ht _).mp
  have hpos : 0 < Real.exp (2*τ)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  rw [ScaledD,mul_comm,← le_div_iff₀ hpos]
  linarith only [h]

end
end Landau.Sharp
