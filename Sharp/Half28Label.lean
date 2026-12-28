module
public import Sharp.Half28Sharp
public import Sharp.Slide28Move
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Half

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ}

open Landau.Sharp.Dual.Prompt.Slide

/-- The translation u is arbitrary. Taking the mean response removes
its deterministic component before paying for the entropy derivative. -/
theorem label [NeZero d] (E : Experiment d) (hd : 2 ≤ d) (hn : Standard μ)
    (ht : 0 < t) (x v u : Space d) (a : ℝ)
    (hf : DifferentiableAt ℝ (fun r => entropyAt (tagLaw μ (x+r • v) 1) t) a) :
    (2*deriv (fun r => entropyAt (tagLaw μ (x+r • v) 1) t) a)^2 ≤
      (d:ℝ)*(bandClock d 0 t)⁻¹*speedSq E.P
        (fun p => Shift.source E μ t v p - Shift.source E μ t 0 p - u) := by
  let β := bandClock d 0 t
  let V : Curve d := fun r => tagResidualCurve μ 0 (x+r • v) t
  let R : Curve d := fun r => (V r).map (translated (r • u))
  let X := fun (r : ℝ) => (translated (r • u)) ∘ Shift.source E μ t (x+r • v)
  have hβ : 0 < β := bandClock_pos_of_pos hd le_rfl zero_le_one ht
  have hbase := tagResidualSystem_linear_solution hn hd le_rfl (hn.diffusivity_nonneg hd)
  have hp (r : ℝ) : IsProbabilityMeasure (V r) := (hbase (x+r • v)).prob t ht.le
  have hm (r : ℝ) : SecondMoments (V r) := (hbase (x+r • v)).second t ht.le
  have hh (r : ℝ) := shifted_law hβ (hm r) (r • u)
  have hl (r : ℝ) : MeasurePreserving (X r) E.P (R r) := by
    have hm' : MeasurePreserving (translated (r • u)) (V r) (R r) :=
      ⟨(translated (r • u)).measurable,rfl⟩
    exact hm'.comp (Shift.source_preserving E μ t ht.le (x+r • v))
  have he (r : ℝ) : Moving.H (law (logMix (R r) 1 β)) =
      entropyAt (tagLaw μ (x+r • v) 1) t := by
    have he' : Moving.H (law (logMix (R r) 1 β)) = Moving.H (law (logMix (V r) 1 β)) :=
      (hh r).2.2.2
    rw [he']
    change Moving.H (law (logMix (tagResidualCurve μ 0 (x+r • v) t) 1 (bandClock d 0 t))) = _
    rw [← CommonLinear.heat hd hn ⟨le_rfl,zero_le_one,hn.diffusivity_nonneg hd⟩
      (x+r • v) zero_lt_one ht]
    rfl
  refine affine hd hβ X _ (fun r => (hh r).1) (fun r => (hh r).2.1) hl he ?_ hf
  intro p q w
  change Shift.source E μ t (x+q • v) w + -(q • u) -
    (Shift.source E μ t (x+p • v) w + -(p • u)) =
      (q-p) • (Shift.source E μ t v w - Shift.source E μ t 0 w - u)
  have h (r : ℝ) :
      Shift.source E μ t (x+r • v) w = Shift.source E μ t x w +
        r • (Shift.source E μ t v w - Shift.source E μ t 0 w) := by
    have he' := Shift.source_aff E μ t x v w r
    rw [Shift.disturbance,smul_sub,← add_sub_assoc] at he'
    exact sub_left_inj.mp he'
  rw [h,h]
  module

#print axioms label

end Half

end
end Landau.Sharp
