module
public import Sharp.RelativeNormal
public import Sharp.GainMoment
public import Sharp.GainConvolution
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem spectral_gain {q : ℕ} {μ : ℝ → ℝ → Measure ℝ} {c v : ℝ≥0}
    (h : SpectralFamily q μ) (hc : c ≠ 0) (hv : v ≠ 0) (t : ℝ≥0)
    {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) :
    Real.log ((v:ℝ)+t) - Real.log v +
      ((v:ℝ)-((c:ℝ)+spectralVariance q r l))*((t:ℝ)/(v*((v:ℝ)+t))) ≤
      2*(noiseEntropy (spectralDensity μ (c+t)) r l -
        noiseEntropy (spectralDensity μ c) r l) := by
  have hct : c+t ≠ 0 := by positivity
  have hvt : v+t ≠ 0 := by positivity
  have ha := spectral_densities h hc
  have hb := spectral_densities h hct
  have h₁ := bridge_density ha _ _ hr hl
  have h₂ := bridge_density hb _ _ hr hl
  obtain ⟨hfa,hea⟩ := rel_normal hv h₁ (ha.density_integrable _ _ hr hl)
    (ha.density_mass _ _ hr hl) (ha.moment_integrable _ _ hr hl)
  obtain ⟨hfb,heb⟩ := rel_normal hvt h₂ (hb.density_integrable _ _ hr hl)
    (hb.density_mass _ _ hr hl) (hb.moment_integrable _ _ hr hl)
  have := h.prob r l
  have hg := gaussian_smoothing hv
  have hh := relative_shift (gaussianReal 0 t) h₁.measurable hg.measurable h₁.positive
    (fun x => (hg.range x).1) (ha.density_integrable _ _ hr hl) hg.integrable
    hfa hfb h₂.positive (fun x => gaussianPDFReal_pos _ _ x hvt)
    (gain_convolution (μ r l) hc) (gain_gaussian hv)
  rw [hea,heb] at hh
  obtain ⟨hi,hb'⟩ := spectral_moment h hr hl
  have hmc : (∫ x, x^2*spectralDensity μ c r l x) =
      (c:ℝ) + (∫ x, x^2 ∂μ r l) := gain_moment hc hi
  have hmt : (∫ x, x^2*spectralDensity μ (c+t) r l x) =
      ((c:ℝ) + (∫ x, x^2 ∂μ r l)) + t := by
    exact (gain_moment hct hi).trans (by rw [NNReal.coe_add]; ring)
  rw [hmc,hmt,NNReal.coe_add] at hh
  exact gain_lower (by positivity) (by positivity) (add_le_add (le_refl _) hb') hh

end
end Landau.Sharp
