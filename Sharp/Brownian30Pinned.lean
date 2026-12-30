module
public import Sharp.Brownian30Canonical
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace BridgeSpectrum

variable {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Fin q → ℝ≥0 → Ω → ℝ}

def family (q : ℕ) := (spectral_existence q).choose

theorem spectral (q : ℕ) : SpectralFamily q (family q) :=
  (spectral_existence q).choose_spec

variable (hB : ∀ i, IsBrownianReal (B i) P) (hi : iIndepFun (fun i ω t => B i t ω) P)
include hB hi

/-- The pinned process gives an explicit version defined at every endpoint. -/
theorem pinned (c : ℝ≥0) (z w : Space q) :
    bridgeMixture P B c z w = family q (r2 (w+(2:ℝ) • z)) (r2 w) ∗ gaussianReal 0 c :=
  (sine_iff (spectral q) (r2_nonneg _) (r2_nonneg _) _).mp (bridge_sine_law hB hi c z w)

/-- At zero added variance the pinned mixture itself realizes the
spectral measure, including the possible zero-dimensional case. -/
theorem pinned_zero (z w : Space q) :
    bridgeMixture P B 0 z w = family q (r2 (w+(2:ℝ) • z)) (r2 w) := by
  obtain ⟨hp,hf⟩ := bridge_sine_law hB hi 0 z w
  have := (spectral q).prob (r2 (w+(2:ℝ) • z)) (r2 w)
  apply Measure.ext_of_charFun
  funext ξ
  rw [hf,(spectral q).formula,max_eq_left (r2_nonneg _),max_eq_left (r2_nonneg _),
    (sine_product q _ _ ξ).tprod_eq]
  simp

/-- The regular conditional distribution and the explicit pinned
version agree for Lebesgue-almost every transverse endpoint. -/
theorem conditional (c : ℝ≥0) (z : Space q) :
    ∀ᵐ w ∂volume, pathConditional P B c z w = bridgeMixture P B c z w := by
  filter_upwards [brownian_spectrum hB hi c z] with w hw
  rw [pinned hB hi]
  exact (sine_iff (spectral q) (r2_nonneg _) (r2_nonneg _) _).mp hw

theorem conditional_zero (z : Space q) :
    ∀ᵐ w ∂volume, pathConditional P B 0 z w =
      family q (r2 (w+(2:ℝ) • z)) (r2 w) := by
  filter_upwards [conditional hB hi 0 z] with w hw
  exact hw.trans (pinned_zero hB hi z w)

#print axioms pinned
#print axioms conditional
#print axioms conditional_zero

end BridgeSpectrum
end
end Landau.Sharp
