module
public import Sharp.PinPower
public import Sharp.BrownianPin
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ}

def realPin (B : ℝ≥0 → Ω → ℝ) (t : ℝ) := pinned B t.toNNReal

theorem pin_process (hB : IsBrownianReal B P) :
    IsGaussianProcess (realPin B) P :=
  (pinned_gaussianProcess hB.toIsPreBrownianReal).comp_right Real.toNNReal

theorem pin_paths (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (fun t => realPin B t ω) := by
  filter_upwards [hB.cont] with ω hω
  unfold realPin pinned
  exact (hω.comp continuous_real_toNNReal).sub
    ((NNReal.continuous_coe.comp continuous_real_toNNReal).mul continuous_const)

theorem pin_mean (hB : IsBrownianReal B P) (t : ℝ) :
    (∫ ω, realPin B t ω ∂P) = 0 := by
  unfold realPin pinned
  rw [integral_sub (hB.integrable_eval _) ((hB.integrable_eval _).const_mul _),
    integral_const_mul, hB.integral_eval, hB.integral_eval, mul_zero, sub_zero]

variable [IsProbabilityMeasure P]

theorem pin_covariance (hB : IsBrownianReal B P) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    cov[realPin B s, realPin B t; P] = pinKernel s t := by
  have h₁ : s.toNNReal ≤ 1 := by
    exact_mod_cast (show (s.toNNReal:ℝ) ≤ (1:ℝ) by rw [Real.coe_toNNReal s hs.1]; exact hs.2)
  have h₂ : t.toNNReal ≤ 1 := by
    exact_mod_cast (show (t.toNNReal:ℝ) ≤ (1:ℝ) by rw [Real.coe_toNNReal t ht.1]; exact ht.2)
  rw [realPin, realPin, pinned_cov hB.toIsPreBrownianReal _ _ h₁ h₂,
    Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1, pinKernel]


theorem brownian_normals (hB : IsBrownianReal B P) :
    NormalCoeffs (pinCoeff (realPin B)) P :=
  pin_coefficients (pin_process hB) (pin_paths hB) (fun t _ => pin_mean hB t)
    (pin_covariance hB)

theorem brownian_energy_bound (hB : IsBrownianReal B P) (z w : ℝ) :
    Integrable (pinEnergy (realPin B) z w) P ∧
    (∫ ω, pinEnergy (realPin B) z w ω ∂P) ≤ z^2 + z*w + w^2/3 + 1/3 :=
  mean_pin_energy (pin_process hB) (pin_paths hB) (fun t _ => pin_mean hB t)
    (pin_covariance hB) z w

end
end Landau.Sharp
