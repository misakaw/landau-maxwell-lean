module
public import Sharp.Slide28Secant
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk

/-- A deterministic translation may be removed before paying for
the finite change in the initial point. -/
theorem transport [NeZero d] (E : Experiment d) (hd : 2 ≤ d) (hn : Standard μ)
    (ht : 0 < t) (x v u : Space d) (a z : ℝ)
    (hf : DifferentiableAt ℝ (fun r => entropyAt (tagLaw μ (x+r • v) 1) t) a) :
    (z-a)*deriv (fun r => entropyAt (tagLaw μ (x+r • v) 1) t) a -
      (z-a)^2*speedSq E.P (fun w => Shift.clockRayVelocity E μ t v w-u)/(2*bandClock d 0 t) ≤
      entropyAt (tagLaw μ (x+z • v) 1) t - entropyAt (tagLaw μ (x+a • v) 1) t := by
  let β := bandClock d 0 t
  let V : Curve d := fun r => tagResidualCurve μ 0 (x+r • v) t
  let R : Curve d := fun r => (V r).map (translated (r • u))
  let X := fun (r : ℝ) => (translated (r • u)) ∘ Shift.clockRay E μ t x v r
  have hβ : 0 < β := bandClock_pos_of_pos hd le_rfl zero_le_one ht
  have hbase := tagResidualSystem_linear_solution hn hd le_rfl (hn.diffusivity_nonneg hd)
  have hp (r : ℝ) : IsProbabilityMeasure (V r) := (hbase (x+r • v)).prob t ht.le
  have hm (r : ℝ) : SecondMoments (V r) := (hbase (x+r • v)).second t ht.le
  have hh (r : ℝ) := shifted_law hβ (hm r) (r • u)
  have hl (r : ℝ) : MeasurePreserving (X r) E.P (law (logMix (R r) 1 β)) := by
    have he := (hh r).2.2.1.comp (Shift.clockRay_preserving E hd hn ht x v r)
    exact he
  have he (r : ℝ) : Moving.H (law (logMix (R r) 1 β)) =
      entropyAt (tagLaw μ (x+r • v) 1) t := by
    have he' : Moving.H (law (logMix (R r) 1 β)) = Moving.H (law (logMix (V r) 1 β)) :=
      (hh r).2.2.2
    rw [he']
    change Moving.H (law (logMix (tagResidualCurve μ 0 (x+r • v) t) 1 (bandClock d 0 t))) = _
    rw [← CommonLinear.heat hd hn ⟨le_rfl,zero_le_one,hn.diffusivity_nonneg hd⟩
      (x+r • v) zero_lt_one ht]
    rfl
  apply support (E:=E) (R:=R) hd hβ (fun r => (hh r).1) (fun r => (hh r).2.1) hl he _ hf z
  intro p q w
  change Shift.clockRay E μ t x v q w+ -(q • u)-(Shift.clockRay E μ t x v p w+ -(p • u)) = _
  rw [← sub_eq_add_neg,← sub_eq_add_neg]
  rw [sub_sub_sub_comm,Shift.clockRay_path,← sub_smul,smul_sub]

theorem lower (E : Experiment 3) (hn : Standard μ₀) (ht : 0 < t) (hb : t ≤ 1/2)
    (k : Fin 3) (v u : Space 3) (h : ℝ) :
    h*valueAt μ₀ t k v -
      h^2*speedSq E.P (fun w => Shift.clockRayVelocity E μ₀ t (Shift.off k v) w-u)/
        (2*bandClock 3 0 t) ≤
      Shift.dilation μ₀ k t v (1+h) - Shift.dilation μ₀ k t v 1 := by
  have hh := transport E Early.h3 hn ht (v k • e k) (Shift.off k v) u 1 (1+h)
    (Shift.dilation_diff Early.h3 hn ht hb k v zero_le_one)
  rw [add_sub_cancel_left] at hh
  exact hh

#print axioms transport
#print axioms lower

end Prompt.Slide

end Dual

end
end Landau.Sharp
