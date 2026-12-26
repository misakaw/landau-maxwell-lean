module
public import Sharp.RealPin
public import Sharp.FiniteBessel
public import Sharp.ModeTransform
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}

theorem brownian_energy_series (hB : IsBrownianReal B P) (z w : ℝ) :
    ∀ᵐ ω ∂P, HasSum (fun n => modePower z w n (pinCoeff (realPin B) n ω))
      (pinEnergy (realPin B) z w ω) := by
  obtain ⟨hi,he⟩ := brownian_energy_bound hB z w
  refine powers_exhaust (brownian_normals hB) hi he ?_
  filter_upwards [pin_paths hB] with ω hω
  intro N
  have hf : Continuous (fun t => shiftedPin (realPin B) z w t ω) := by
    unfold shiftedPin
    fun_prop
  have h := finite_bessel (U := fun i : Fin N => sineWave i.val)
    (fun i => by unfold sineWave; fun_prop)
    (by intro i j; rw [sine_orthogonal]; simp [Fin.val_inj]) hf
  simp_rw [shifted_pin_coeff hω z w] at h
  rw [← Fin.sum_univ_eq_sum_range (fun n => modePower z w n (pinCoeff (realPin B) n ω))]
  exact h

theorem brownian_energy_transform (hB : IsBrownianReal B P) (z w ξ : ℝ) :
    (∫ ω, Real.exp (-(ξ^2 * pinEnergy (realPin B) z w ω)/2) ∂P) =
      Real.exp (-spectralCost 1 ((w+2*z)^2) (w^2) ξ) :=
  infinite_mode_transform (brownian_normals hB) (brownian_energy_series hB z w) ξ

end
end Landau.Sharp
