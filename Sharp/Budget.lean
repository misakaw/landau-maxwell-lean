module
public import Sharp.Minimum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

/-- An arbitrary auxiliary probability space is allowed, provided the observed
variable has exactly the given law. -/
def ScoreBudget (ρ : Measure (Space d)) (M : Fin d → ℝ) (B : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : Ω → Space d)
    (U : Channel d → Ω → ℝ), IsProbabilityMeasure P ∧
    MeasurePreserving Y P ρ ∧ WeakScores P Y U ∧ scoreCost P M 1 U ≤ B

theorem budget_iff (hd : 2 ≤ d) (hv : MomentFlow ν) (ht : 0 < t) (C : ℝ) :
    ScaledD ν t ≤ C ↔ ScoreBudget (ν t) (prescribed (ν 0) t)
      ((d:ℝ)+C/(Real.exp (2*t)-1)) := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2*t))
  rw [ScaledD,mul_comm,← le_div_iff₀ hp]
  constructor
  · intro h
    have := (hv.normal t ht.le).prob
    obtain ⟨U,hu,he⟩ := (score_minimum hd hv ht (MeasurePreserving.id (ν t))).1
    exact ⟨Space d,inferInstance,ν t,id,U,inferInstance,MeasurePreserving.id _,hu,
      he.trans_le (by linarith only [h])⟩
  rintro ⟨Ω,m,P,Y,U,hp',hy,hu,hc⟩
  linarith only [hc,score_bound hd hv ht hy hu]

def BoundedScores [NeZero d] (E : Experiment d) : Prop :=
  ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
    ∀ t, 0 < t → ScoreBudget (E.pathLaw ρ t) (prescribed ρ t)
      ((d:ℝ)+((d:ℝ)+1)/(Real.exp (2*t)-1))

theorem experiment_iff_scores [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    ExperimentCap E ↔ BoundedScores E := by
  unfold ExperimentCap BoundedScores
  refine forall_congr' fun ρ => forall_congr' fun hs => forall_congr' fun _ =>
    forall_congr' fun τ => forall_congr' fun hτ => ?_
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  rw [budget_iff hd hv hτ,he]

#print axioms budget_iff
#print axioms experiment_iff_scores
end
end Landau.Sharp
