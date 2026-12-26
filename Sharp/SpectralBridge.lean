module
public import Sharp.BridgeIsotropy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Landau.Velocity.Walk Landau.Dynamics
open scoped NNReal

variable {q : ℕ} {c : ℝ≥0} {P : Space q → Space q → Measure ℝ}

def endpointTerm (P : Space q → Space q → Measure ℝ) (z w : Space q) :=
  gauss 2 w * lawEntropy (P z w)

def endpointAverage (P : Space q → Space q → Measure ℝ) (z : Space q) :=
  ∫ w, endpointTerm P z w

/-- The exceptional set of endpoints may depend on z. -/
def EndpointSpectrum (c : ℝ≥0) (P : Space q → Space q → Measure ℝ) : Prop :=
  ∀ z, ∀ᵐ w ∂volume, SineLaw q c (r2 (w + (2:ℝ) • z)) (r2 w) (P z w)

theorem endpoint_identification (hc : c ≠ 0) (hp : EndpointSpectrum c P)
    {μ : ℝ → ℝ → Measure ℝ} (h : SpectralFamily q μ) (z : Space q) :
    endpointTerm P z =ᵐ[volume]
      bridgeTerm (noiseEntropy (spectralDensity μ c)) ((2:ℝ) • z) 1 := by
  filter_upwards [hp z] with w hw
  unfold endpointTerm bridgeTerm noiseEntropy
  rw [one_smul, (spectral_unique h hc (r2_nonneg _) (r2_nonneg _) _).mp hw,
    law_entropy_density (bridge_density (spectral_densities h hc)
      _ _ (r2_nonneg _) (r2_nonneg _))]

theorem endpoint_integrable (hc : c ≠ 0) (hp : EndpointSpectrum c P) (z : Space q) :
    Integrable (endpointTerm P z) volume := by
  obtain ⟨μ, h⟩ := spectral_existence q
  exact (bridge_finite (spectral_densities h hc) _ _).congr
    (endpoint_identification hc hp h z).symm

theorem endpoint_radial (hc : c ≠ 0) (hp : EndpointSpectrum c P)
    {x y : Space q} (hxy : r2 x ≤ r2 y) :
    endpointAverage P x ≤ endpointAverage P y := by
  obtain ⟨μ, h⟩ := spectral_existence q
  unfold endpointAverage
  rw [integral_congr_ae (endpoint_identification hc hp h x),
    integral_congr_ae (endpoint_identification hc hp h y)]
  apply bridge_radial (fun v => (spectral_monotone h hc v).1)
  rw [scaled_radius, scaled_radius]
  exact mul_le_mul_of_nonneg_left hxy (sq_nonneg _)

/-- Existence, finiteness and radial monotonicity for the specified spectral
model. This statement requires no input laws or entropy inequalities. -/
theorem spectral_bridge (q : ℕ) (hc : c ≠ 0) :
    ∃ P : Space q → Space q → Measure ℝ,
      (∀ z w, SineLaw q c (r2 (w + (2:ℝ) • z)) (r2 w) (P z w)) ∧
      (∀ z, Integrable (endpointTerm P z) volume) ∧
      (∀ x y, r2 x ≤ r2 y → endpointAverage P x ≤ endpointAverage P y) ∧
      (∀ (v : Space q) a b, HasDerivAt (endpointEntropy P v) b a → 0 ≤ a*b) := by
  choose P hp using fun (z w : Space q) =>
    (sine_law_unique q hc (r2_nonneg (w + (2:ℝ) • z)) (r2_nonneg w)).exists
  have he : EndpointSpectrum c P := fun z => ae_of_all _ (hp z)
  exact ⟨P, hp, endpoint_integrable hc he, fun _ _ => endpoint_radial hc he,
    fun v => (endpoint_monotone hc hp v).2⟩


end
end Landau.Sharp
