module
public import Sharp.PathSpectrum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

theorem brownian_spectrum
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) (c : ℝ≥0) :
    EndpointSpectrum c (pathConditional P B c) := by
  intro z
  exact (volume_absolutelyContinuous_pi_gaussian_fin q).ae_le (path_spectrum_gaussian hB hi c z)

theorem brownian_endpoint_radial
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) {c : ℝ≥0} (hc : c ≠ 0) {x y : Space q} (hxy : r2 x ≤ r2 y) :
    endpointAverage (pathConditional P B c) x ≤ endpointAverage (pathConditional P B c) y :=
  endpoint_radial hc (brownian_spectrum hB hi c) hxy

theorem brownian_conditional_density
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) {c : ℝ≥0} (hc : c ≠ 0)
    {μ : ℝ → ℝ → Measure ℝ} (hs : SpectralFamily q μ) (z : Space q) :
    ∀ᵐ w ∂volume, pathConditional P B c z w =
      lineLaw (spectralDensity μ c (r2 (w+(2:ℝ) • z)) (r2 w)) := by
  filter_upwards [brownian_spectrum hB hi c z] with w hw
  exact (spectral_unique hs hc (r2_nonneg _) (r2_nonneg _) _).mp hw

end
end Landau.Sharp
