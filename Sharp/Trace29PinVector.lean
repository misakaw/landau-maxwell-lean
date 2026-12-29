module
public import Sharp.Trace29Pin
public import Sharp.StatsIndependence
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Interval BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Trace29Pin
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

def meanFromBridgeStats (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (evalStats (-1) u.2 - u.1.1 - 1/3) / (2 * Real.sqrt 2)

theorem measurable_meanFromBridgeStats : Measurable meanFromBridgeStats := by
  unfold meanFromBridgeStats evalStats
  fun_prop

omit [IsProbabilityMeasure P] in
theorem average_ae_meanFromBridgeStats (i : Fin q)
    (hB : ∀ i, IsBrownianReal (B i) P) :
    average (B i) =ᵐ[P]
      fun ω => meanFromBridgeStats (bridgeStats (B i) 0 ω, bridgeStats (B i) 1 ω) := by
  filter_upwards [pin_paths (hB i)] with ω hω
  have hlin := PinForm.linear (X := B i) (o := ω) hω
  dsimp [average, PinForm.meanPin] at hlin ⊢
  unfold meanFromBridgeStats
  have hden : 2 * Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hden]
  linarith [hlin]

omit [IsProbabilityMeasure P] in
theorem averages_independent (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) :
    iIndepFun (fun i ω => average (B i) ω) P := by
  classical
  let g (i : Fin q) (p : ℝ≥0 → ℝ) :=
    (sampledStats (0 : ℝ) (fun t => p t.1 - (t.1 : ℝ) * p 1),
      sampledStats (1 : ℝ) (fun t => p t.1 - (t.1 : ℝ) * p 1))
  have hg : ∀ i, Measurable (g i) := by
    intro i
    exact (sampledStats_measurable 0).comp (by fun_prop) |>.prodMk
      ((sampledStats_measurable 1).comp (by fun_prop))
  have hsample := hi.comp g hg
  have hstats : iIndepFun (fun i ω =>
      (bridgeStats (B i) 0 ω, bridgeStats (B i) 1 ω)) P := by
    refine iIndepFun.congr (f := fun i ω => g i (fun t => B i t ω)) ?_ hsample
    intro i
    filter_upwards [sampledStats_eq (hB i) 0, sampledStats_eq (hB i) 1] with ω h0 h1
    exact Prod.ext h0 h1
  have hmeans := hstats.comp (fun _ => meanFromBridgeStats)
    (fun _ => measurable_meanFromBridgeStats)
  refine iIndepFun.congr (f := fun i ω =>
      meanFromBridgeStats (bridgeStats (B i) 0 ω, bridgeStats (B i) 1 ω)) ?_ hmeans
  intro i
  exact (average_ae_meanFromBridgeStats i hB).symm

theorem average_cross_moment (i j : Fin q) (hij : i ≠ j)
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) :
    (∫ ω, average (B i) ω * average (B j) ω ∂P) = 0 := by
  have hInd := (averages_independent hB hi).indepFun hij
  have hSi := average_scalar i hB
  have hSj := average_scalar j hB
  have hmul := hInd.integral_mul_eq_mul_integral hSi.2.1.aestronglyMeasurable
    hSj.2.1.aestronglyMeasurable
  change (∫ ω, average (B i) ω * average (B j) ω ∂P) = _ at hmul
  rw [hmul, hSi.2.2.1, hSj.2.2.1]
  ring

end Trace29Pin
end
end Landau.Sharp
