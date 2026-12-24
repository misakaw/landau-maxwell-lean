module

public import Landau.NormalizedMeasure

@[expose] public section

/-! The exact temperature tensor and a uniform-in-direction ellipticity
estimate. These hold in the original coordinate system, with no assumption
on the rank of the normalized initial measure. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

theorem Weak.normalized_at (h : Weak ν) (h₀ : Normalized (ν 0)) (ht : 0 ≤ t) :
    Normalized (ν t) :=
  ⟨h.second t ht,HighMoments.probability_at h h₀ ht,HighMoments.centered_at h h₀ ht,
    (h.second t ht).total.value.trans (HighMoments.energy_eq h h₀ ht)⟩

theorem Weak.covariance_formula (h : Weak ν) (h₀ : Normalized (ν 0)) (ht : 0 ≤ t) (i j : Fin d) :
    rawMoment (ν t) i j = (if i = j then 1-thermalFactor d t else 0) +
      thermalFactor d t * rawMoment (ν 0) i j := by
  rw [HighMoments.pairMoment_explicit h h₀ ht i j,thermalFactor,relaxationRate]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    ring
  rw [ite_eq_right hij,ite_eq_right hij,zero_add]

def temperatureForm (μ : Measure (Space d)) (z : Space d) :=
  ∑ i, ∑ j, (z i * z j) * rawMoment μ i j

def mediumForm (μ : Measure (Space d)) (z : Space d) :=
  ((d:ℝ) * r2 z - temperatureForm μ z) / order d

theorem SecondMoments.temperature (h : SecondMoments μ) (z : Space d) :
    Mean μ (temperatureForm μ z) (fun x => (vdot z x)^2) := by
  have hu := Mean.univ (fun i => Mean.univ (fun j => (h.mean_raw i j).scale (z i*z j)))
  apply hu.congr
  intro x
  rw [vdot,sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Normalized.temperature_le (h : Normalized μ) (z : Space d) :
    temperatureForm μ z ≤ (d:ℝ) * r2 z := by
  have hh := h.temperature z
  rw [← hh.value,mul_comm (d:ℝ),← h.energy,← integral_const_mul]
  exact integral_mono hh.integrable (h.toSecondMoments.total.integrable.const_mul _)
    (fun x => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z x)

theorem Weak.temperature_formula (h : Weak ν) (h₀ : Normalized (ν 0)) (ht : 0 ≤ t) (z : Space d) :
    temperatureForm (ν t) z = (1-thermalFactor d t) * r2 z +
      thermalFactor d t * temperatureForm (ν 0) z := by
  unfold temperatureForm r2
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [h.covariance_formula h₀ ht i,mul_add,Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp only [ite_true]; ring
    · exact fun j _ hji => by rw [ite_eq_right (Ne.symm hji),mul_zero]
    · simp
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Weak.ellipticity (h : Weak ν) (h₀ : Normalized (ν 0)) (ht : 0 ≤ t) (z : Space d) :
    (1-thermalFactor d t) * r2 z ≤ mediumForm (ν t) z := by
  rw [mediumForm,le_div_iff₀ (order_pos h.dim),h.temperature_formula h₀ ht,order]
  linarith only [mul_le_mul_of_nonneg_left (h₀.temperature_le z) (thermalFactor_pos d t).le]

end
end Landau.Velocity
