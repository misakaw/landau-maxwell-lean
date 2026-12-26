module
public import Sharp.RawConditional
public import Sharp.EndpointVariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000


def pathSignal {Ω : Type*} {q : ℕ} (B : Fin q → ℝ≥0 → Ω → ℝ)
    (c : ℝ≥0) (z : Space q) (p : Ω × ℝ) :=
  p.2 * Real.sqrt ((c:ℝ) +
    ∫ t in (0:ℝ)..1, r2 (z + Real.sqrt 2 • (fun i => B i t.toNNReal p.1)))

def pathConditional {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (B : Fin q → ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (z w : Space q) : Measure ℝ :=
  condDistrib (pathSignal B c z) (rawEndpoint B) (P.prod (gaussianReal 0 1)) w

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem pathSignal_ae (hB : ∀ i, IsBrownianReal (B i) P) (c : ℝ≥0) (z : Space q) :
    pathSignal B c z =ᵐ[P.prod (gaussianReal 0 1)] rawSignal B c z := by
  have hb : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => B i t ω) :=
    ae_all_iff.mpr fun i => (hB i).cont
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb] with p hp
  have hm (i : Fin q) : Continuous (fun t : ℝ => B i t.toNNReal p.1) :=
    (hp i).comp continuous_real_toNNReal
  unfold pathSignal rawSignal rawEnergy r2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (fun t : ℝ => (z i + Real.sqrt 2 * B i t.toNNReal p.1)^2)
      by fun_prop).intervalIntegrable _ _), mul_comm]

theorem path_spectrum_gaussian
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (c : ℝ≥0) (z : Space q) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin q => gaussianReal 0 2),
      SineLaw q c (r2 (w + (2:ℝ) • z)) (r2 w) (pathConditional P B c z w) := by
  rw [← realEnd_map_eq_pi hB hi]
  filter_upwards [raw_conditional_eq hB hi c z] with w hw
  unfold pathConditional
  rw [condDistrib_congr_left (pathSignal_ae hB c z)]
  change SineLaw _ _ _ _ (rawConditional P B c z w)
  rw [hw]
  exact bridge_sine_law hB hi c z w

end
end Landau.Sharp
