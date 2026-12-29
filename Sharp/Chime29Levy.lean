module
public import Sharp.GradDense28Fourier
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open HighLaw28 (phase)
variable {μ : Measure (Space d)} {ρ : ℕ → Measure (Space d)} {n m : ℕ} {k : Space d}
open Landau.Sharp.Dual

open ProbabilityTheory Landau.Velocity.Walk
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction

def coordinateCharFun (μ : Measure (Space d)) (k : (Space d)) : ℂ :=
  charFun (μ.map (WithLp.toLp 2)) (WithLp.toLp 2 k)

lemma coordinateCharFun_eq_integral (μ : Measure (Space d)) (k : (Space d)) :
    coordinateCharFun μ k = ∫ z, Complex.exp (Complex.I * (phase k z : ℂ)) ∂μ := by
  unfold coordinateCharFun
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [PiLp.inner_apply, HighLaw28.phase, mul_comm]

lemma coordinateCharFun_tendsto_pairing
    (μs : ℕ → Measure (Space d)) (μlim : Measure (Space d))
    (hμs : ∀ n, IsProbabilityMeasure (μs n)) (hμlim : IsProbabilityMeasure μlim)
    (hcf : ∀ k : (Space d),
      Tendsto (fun n => coordinateCharFun (μs n) k) atTop
        (𝓝 (coordinateCharFun μlim k)))
    (φ : (Space d) → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (μs n) φ) atTop (𝓝 (pairing μlim φ)) := by
  let E := WithLp 2 (Space d)
  let P : ℕ → ProbabilityMeasure E := fun n =>
    ⟨(μs n).map (WithLp.toLp 2), by infer_instance⟩
  let Plim : ProbabilityMeasure E :=
    ⟨μlim.map (WithLp.toLp 2), by infer_instance⟩
  have hweak : Tendsto P atTop (𝓝 Plim) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    simpa [P, Plim, coordinateCharFun] using hcf (WithLp.ofLp t)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hweak
  let f : E →ᵇ ℝ := ofCompactSupport
    (fun z : E => φ (WithLp.ofLp z)) (hφ.comp (PiLp.continuous_ofLp 2 _))
    (hc.comp_homeomorph (PiLp.homeomorph 2 _))
  have hp (μ : Measure (Space d)) :
      (∫ z : E, f z ∂(μ.map (WithLp.toLp 2))) = pairing μ φ := by
    rw [pairing]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [f, ofCompactSupport]
  have hh := hweak f
  simpa only [P, Plim, ProbabilityMeasure.coe_mk, hp] using hh



#print axioms coordinateCharFun_tendsto_pairing

end Chime
end
end Landau.Sharp
