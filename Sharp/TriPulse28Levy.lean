module
public import Sharp.TriPulse28Jump
public import Sharp.ScoreLaw28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open ProbabilityTheory Landau.Velocity.Walk
open scoped ENNReal RealInnerProductSpace BoundedContinuousFunction

def coordinateCharFun (μ : Measure V) (k : V) : ℂ :=
  charFun (μ.map (WithLp.toLp 2)) (WithLp.toLp 2 k)

lemma coordinateCharFun_eq_integral (μ : Measure V) (k : V) :
    coordinateCharFun μ k = ∫ z, Complex.exp (Complex.I * (HighLaw28.phase k z : ℂ)) ∂μ := by
  unfold coordinateCharFun
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp [PiLp.inner_apply, HighLaw28.phase, mul_comm]

lemma coordinateCharFun_tendsto_pairing
    (μs : ℕ → Measure V) (μlim : Measure V)
    (hμs : ∀ n, IsProbabilityMeasure (μs n)) (hμlim : IsProbabilityMeasure μlim)
    (hcf : ∀ k : V,
      Tendsto (fun n => coordinateCharFun (μs n) k) atTop
        (𝓝 (coordinateCharFun μlim k)))
    (φ : V → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (μs n) φ) atTop (𝓝 (pairing μlim φ)) := by
  let E := WithLp 2 V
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
  have hp (μ : Measure V) :
      (∫ z : E, f z ∂(μ.map (WithLp.toLp 2))) = pairing μ φ := by
    rw [pairing]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [f, ofCompactSupport]
  have hh := hweak f
  simpa only [P, Plim, ProbabilityMeasure.coe_mk, hp] using hh


theorem transform_tendsto (μs : ℕ → Measure V) (μ : Measure V)
    (hμs : ∀ n, 0 < n → IsProbabilityMeasure (μs n)) (hμ : IsProbabilityMeasure μ)
    (hcf : ∀ k : V, Tendsto (fun n => transform (μs n) k) atTop (𝓝 (transform μ k)))
    (φ : V → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (μs n) φ) atTop (𝓝 (pairing μ φ)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine coordinateCharFun_tendsto_pairing (fun n => μs (n+1)) μ
    (fun n => hμs _ (Nat.succ_pos n)) hμ ?_ φ hφ hc
  intro k
  simp only [coordinateCharFun_eq_integral]
  exact (hcf k).comp (tendsto_add_atTop_nat 1)

#print axioms transform_tendsto

end TriPulse
end
end Landau.Sharp
