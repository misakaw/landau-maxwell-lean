module
public import Sharp.JointEntropy
public import Sharp.PathDensity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} {B : Fin q → ℝ≥0 → Ω → ℝ}

/-- Joint differential entropy of the endpoint and the independent-normal
variance mixture built from the entire Brownian path. -/
def brownianPsi (P : Measure Ω) (B : Fin q → ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (z : Space q) :=
  jointEntropy (pathLaw P B c z)

theorem psi_decomposition
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) {c : ℝ≥0} (hc : c ≠ 0) (z : Space q) :
    brownianPsi P B c z = endpointAverage (pathConditional P B c) z -
      ∫ w : Space q, marginalEnergy w := by
  obtain ⟨μ, hs⟩ := spectral_existence q
  unfold brownianPsi endpointAverage
  rw [path_joint_density hB hi hc hs, joint_factorization (spectral_densities hs hc),
    integral_congr_ae (endpoint_identification hc (brownian_spectrum hB hi c) hs z)]

theorem brownianPsi_radial
    (hB : ∀ i, IsBrownianReal (B i) P)
    (hi : iIndepFun (fun i ω t => B i t ω) P) {c : ℝ≥0} (hc : c ≠ 0) {x y : Space q} (hxy : r2 x ≤ r2 y) :
    brownianPsi P B c x ≤ brownianPsi P B c y := by
  rw [psi_decomposition hB hi hc, psi_decomposition hB hi hc]
  exact sub_le_sub (brownian_endpoint_radial hB hi hc hxy) le_rfl

end
end Landau.Sharp
