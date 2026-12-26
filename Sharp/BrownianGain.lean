module
public import Sharp.BridgeGain
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

theorem brownianPsi_gain
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) {c : ℝ≥0} (hc : c ≠ 0) (t : ℝ≥0)
    (z : Space q) :
    Real.log ((c:ℝ)+q+r2 z+t) - Real.log ((c:ℝ)+q+r2 z) ≤
      2*(brownianPsi P B (c+t) z - brownianPsi P B c z) := by
  have hct : c+t ≠ 0 := by positivity
  obtain ⟨μ, h⟩ := spectral_existence q
  rw [psi_decomposition hB hi hct, psi_decomposition hB hi hc,sub_sub_sub_cancel_right]
  unfold endpointAverage
  rw [integral_congr_ae (endpoint_identification hc (brownian_spectrum hB hi c) h z),
      integral_congr_ae (endpoint_identification hct (brownian_spectrum hB hi (c+t)) h z)]
  exact bridge_gain h hc t z

theorem brownianPsi_joint_gain
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) {c : ℝ≥0} (hc : c ≠ 0) (t : ℝ≥0)
    {z w : Space q} (hw : r2 z ≤ r2 w) :
    Real.log ((c:ℝ)+q+r2 z+t) - Real.log ((c:ℝ)+q+r2 z) ≤
      2*(brownianPsi P B (c+t) w - brownianPsi P B c z) := by
  linarith only [brownianPsi_gain hB hi hc t z, brownianPsi_radial hB hi
    (by positivity : c+t ≠ 0) hw]

end
end Landau.Sharp
