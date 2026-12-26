module
public import Sharp.JointFactors
public import Sharp.EndpointDensity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000


def pathLaw {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (P : Measure Ω)
    (B : Fin q → ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (z : Space q) : Measure (Space q × ℝ) :=
  (P.prod (gaussianReal 0 1)).map (fun p => (rawEndpoint B p, pathSignal B c z p))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

theorem path_joint_density
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) {c : ℝ≥0} (hc : c ≠ 0)
    {μ : ℝ → ℝ → Measure ℝ} (hs : SpectralFamily q μ) (z : Space q) :
    pathLaw P B c z = volume.withDensity (fun u =>
      ENNReal.ofReal (jointDensity (spectralDensity μ c) z u)) := by
  have hg : Measurable (gauss (d := q) 2) := (smooth_gauss 2).continuous.measurable
  have hv := endpoint_density q
  have hprob : IsProbabilityMeasure ((volume : Measure (Space q)).withDensity
      (fun w => ENNReal.ofReal (gauss 2 w))) := by
    rw [← hv]
    infer_instance
  unfold pathLaw
  rw [← compProd_map_condDistrib (rawEndpoint_meas hB) (pathSignal_meas hB c z),
    rawEndpoint_map hB hi, hv]
  exact joint_comp_density (p := fiberDensity (spectralDensity μ c) z) hg
    (fun w => (gauss_pos w (by norm_num)).le)
    (fiberDensity_meas (spectral_densities hs hc) z)
    (brownian_conditional_density hB hi hc hs z) hprob

end
end Landau.Sharp
