module
public import Sharp.TimeFatou
public import Sharp.GreenIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem shifted_square {U : Ω → ℝ} (h : MemLp U 2 P)
    (h0 : (∫ ω, U ω ∂P) = 0) (b a : ℝ) :
    Integrable (fun ω => (b + a * U ω)^2) P ∧
    (∫ ω, (b + a * U ω)^2 ∂P) = b^2 + a^2 * cov[U,U;P] := by
  have hu : Integrable U P := h.integrable (by norm_num)
  have hs : Integrable (fun ω => U ω ^ 2) P := h.integrable_sq
  have he : (fun ω => (b+a*U ω)^2) =
      (fun ω => b^2 + (2*b*a)*U ω + a^2*U ω^2) := by funext ω; ring
  have h₁ : Integrable (fun ω => b^2 + (2*b*a)*U ω) P :=
    (integrable_const _).add (hu.const_mul _)
  rw [he]
  refine ⟨h₁.add (hs.const_mul _),?_⟩
  rw [integral_add h₁ (hs.const_mul _),integral_add (integrable_const _) (hu.const_mul _),
    integral_const_mul, integral_const_mul, covariance_eq_sub h h]
  simp [h0, sq]

def shiftedPin {Ω : Type*} (X : ℝ → Ω → ℝ) (z w t : ℝ) (ω : Ω) :=
  z + t*w + Real.sqrt 2 * X t ω

def pinEnergy {Ω : Type*} (X : ℝ → Ω → ℝ) (z w : ℝ) (ω : Ω) :=
  ∫ t in (0:ℝ)..1, shiftedPin X z w t ω ^ 2

theorem mean_pin_energy {X : ℝ → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hx : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, (∫ ω, X t ω ∂P) = 0)
    (hk : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, cov[X s, X t; P] = pinKernel s t)
    (z w : ℝ) : Integrable (pinEnergy X z w) P ∧
    (∫ ω, pinEnergy X z w ω ∂P) ≤ z^2 + z*w + w^2/3 + 1/3 := by
  let m := fun t : ℝ => z^2 + (2*z*w+2)*t + (w^2-2)*t^2
  have he : (∫ t in (0:ℝ)..1, m t) = z^2 + z*w + w^2/3 + 1/3 := by
    unfold m
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, smul_eq_mul]
    · norm_num
      ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [← he]
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    shifted_square (hX.hasGaussianLaw_eval t).memLp_two (h0 t ht) (z+t*w) (Real.sqrt 2)
  apply path_energy_le (X := shiftedPin X z w) _ (show Continuous m by unfold m; fun_prop)
    (fun t ht => (hi t ht).1)
  · intro t ht
    unfold shiftedPin
    rw [(hi t ht).2, hk t ht t ht, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp only [pinKernel, min_self, m]
    ring
  · filter_upwards [hx] with ω hω
    unfold shiftedPin
    fun_prop


end
end Landau.Sharp
