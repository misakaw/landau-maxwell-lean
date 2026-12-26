module
public import Sharp.PinSummary
public import Sharp.VectorPairs
public import Sharp.PinQuadrature
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}


def sampledStats (z : ℝ) (p : ↥unitTimes → ℝ) := (sampleEnergy z 0 p, sampleEnergy z 1 p)

theorem sampledStats_measurable (z : ℝ) : Measurable (sampledStats z) := by
  have hm (w : ℝ) : Measurable (fun p : ↥unitTimes → ℝ => sampleEnergy z w p) := by
    unfold sampleEnergy
    apply Measurable.limsup
    intro n
    classical
    apply Finset.measurable_sum
    intro t _
    fun_prop
  exact (hm 0).prodMk (hm 1)

omit [IsProbabilityMeasure P] in
theorem sampledStats_eq {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (z : ℝ) :
    (fun ω => sampledStats z (fun t => pinned X t.1 ω)) =ᵐ[P] bridgeStats X z := by
  filter_upwards [hX.cont] with ω hω
  exact Prod.ext (sampleEnergy_eq hω z 0) (sampleEnergy_eq hω z 1)

theorem stats_endpoint {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (z : ℝ) :
    IndepFun (bridgeStats X z) (realEnd X) P := by
  have hi := (pinned_indep hX.toIsPreBrownianReal).comp (sampledStats_measurable z)
    (show Measurable (fun t : ℝ => Real.sqrt 2 * t) by fun_prop)
  exact hi.congr (sampledStats_eq hX z) .rfl

theorem stats_meas {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (z : ℝ) :
    AEMeasurable (bridgeStats X z) P :=
  (brownian_energy_bound hX z 0).1.aemeasurable.prodMk
    (brownian_energy_bound hX z 1).1.aemeasurable

omit [IsProbabilityMeasure P] in
theorem realEnd_meas {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) :
    AEMeasurable (realEnd X) P :=
  aemeasurable_const.mul (hX.integrable_eval _).aemeasurable

omit [IsProbabilityMeasure P] in
theorem stats_pairs
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (z : Space q) :
    iIndepFun (fun i ω => (bridgeStats (B i) (z i) ω, realEnd (B i) ω)) P := by
  let g := fun (i : Fin q) (b : ℝ≥0 → ℝ) =>
    (sampledStats (z i) (fun t => b t.1 - (t.1 : ℝ) * b 1), Real.sqrt 2 * b 1)
  have hg : ∀ i, Measurable (g i) := by
    intro i
    apply Measurable.prodMk
    · apply (sampledStats_measurable (z i)).comp
      fun_prop
    · fun_prop
  refine iIndepFun.congr (f := fun i => g i ∘ (fun ω t => B i t ω)) ?_ (hi.comp g hg)
  intro i
  filter_upwards [sampledStats_eq (hB i) (z i)] with ω h
  exact Prod.ext h rfl

theorem stats_indep
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (z : Space q) :
    IndepFun (fun ω i => bridgeStats (B i) (z i) ω) (fun ω i => realEnd (B i) ω) P :=
  independent_arrays (fun i => stats_meas (hB i) (z i)) (fun i => realEnd_meas (hB i))
    (stats_pairs hB hi z) (fun i => stats_endpoint (hB i) (z i))

end
end Landau.Sharp
