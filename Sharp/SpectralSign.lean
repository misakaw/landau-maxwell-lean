module
public import Sharp.SineLaw
public import Sharp.LaplaceJump
public import Sharp.CentralJump
public import Sharp.FourierMoment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped NNReal
open ProbabilityTheory

open Landau.Velocity.Walk Landau.Dynamics

theorem jump_existence {a : ℕ → ℝ} (ha : JumpScales a) : ExponentLaws (jumpExponent a) := by
  apply jump_laws ha
  intro n
  obtain ⟨P, hP, h⟩ := laplace_jump (ha.nonneg n)
  exact single_exponent (ha.nonneg n) P h

theorem spectral_existence (q : ℕ) : ∃ μ, SpectralFamily q μ :=
  spectral_assembly (central_series scales_bridge (fun n => central_jump
    (scales_bridge.nonneg n)) q) (jump_existence scales_odd) (jump_existence scales_even)

variable {q : ℕ} {μ : ℝ → ℝ → Measure ℝ} {c : ℝ≥0}

theorem spectral_moment (h : SpectralFamily q μ) {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) :
    Integrable (fun x => x^2) (μ r l) ∧
      (∫ x, x^2 ∂μ r l) ≤ spectralVariance q r l := by
  have := h.prob r l
  obtain ⟨hi, hu⟩ := moment_of_char
    (div_nonneg (spectral_variance_control q hr hl).1 (by norm_num : (0:ℝ) ≤ 2))
    (spectral_char_bound h hr hl)
  exact ⟨hi, by linarith only [hu]⟩

theorem spectral_densities (h : SpectralFamily q μ) (hc : c ≠ 0) :
    BridgeDensities (spectralDensity μ c) (Real.sqrt (2 * Real.pi * c))⁻¹
      (shiftControl (gaussianPDFReal 0 c) (spectralVariance q 1 1)) := by
  have hf := gaussian_smoothing hc
  exact smoothed_densities (spectral_splitting h (jump_existence scales_odd)
    (jump_existence scales_even)) hf
    (spectral_variance_control q zero_le_one zero_le_one).1
    (fun _ _ hr hl => ⟨(spectral_moment h hr hl).1,
      (spectral_moment h hr hl).2.trans (spectral_variance_control q hr hl).2⟩)
    (spectral_measurable h hf.measurable)

theorem spectral_monotone (h : SpectralFamily q μ) (hc : c ≠ 0) (v : Space q) :
    let H := bridgeFunctional (noiseEntropy (spectralDensity μ c)) v
    MonotoneOn H (Ici 0) ∧ ∀ a b, HasDerivAt H b a → 0 ≤ a*b := by
  have hf := gaussian_smoothing hc
  have hb : ∀ x, ‖gaussianPDFReal 0 c x‖ ≤ (Real.sqrt (2 * Real.pi * c))⁻¹ := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (hf.range x).1]
    exact (hf.range x).2
  have ht := convolution_bridge (spectral_densities h hc)
    (fourier_increments (spectral_splitting h (jump_existence scales_odd)
      (jump_existence scales_even)) hf.measurable hb) v
  refine ⟨ht.1, ?_⟩
  intro a b hd
  rw [← hd.deriv]
  exact ht.2 a

/-- A unique probability law for every pair of nonnegative parameters,
including both zero parameters. -/
theorem sine_law_unique (q : ℕ) (hc : c ≠ 0) {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) :
    ∃! P : Measure ℝ, SineLaw q c r l P := by
  obtain ⟨μ, h⟩ := spectral_existence q
  exact ⟨_, (spectral_unique h hc hr hl _).mpr rfl,
    fun P hP => (spectral_unique h hc hr hl P).mp hP⟩

/-- Entropy along every ray for the exact infinite-product model. -/
theorem endpoint_monotone (hc : c ≠ 0) {P : Space q → Space q → Measure ℝ}
    (hp : ∀ z w, SineLaw q c (r2 (w + (2:ℝ) • z)) (r2 w) (P z w))
    (v : Space q) :
    MonotoneOn (endpointEntropy P v) (Ici 0) ∧
      ∀ a b, HasDerivAt (endpointEntropy P v) b a → 0 ≤ a*b := by
  obtain ⟨μ, h⟩ := spectral_existence q
  rw [endpoint_formula h hc (spectral_densities h hc) hp v]
  exact spectral_monotone h hc _


end
end Landau.Sharp
