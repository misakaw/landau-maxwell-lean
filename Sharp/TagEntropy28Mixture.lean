module
public import Sharp.TagEntropy28LLR
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Landau.Velocity.Atom

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Taking a finite probability mixture commutes with forming the measure of a
nonnegative Lebesgue density. -/
theorem Cloud.combine_densityMeasure (A : Cloud ι d) (ρ : ι → Space d → ℝ)
    (hρ : ∀ k x, 0 ≤ ρ k x) (hmeas : ∀ k, Measurable (ρ k)) :
    A.combine (fun k => densityMeasure (ρ k)) =
      densityMeasure (fun x => ∑ k, A.p k * ρ k x) := by
  rw [Cloud.combine, densityMeasure]
  have hfun : (fun x => ENNReal.ofReal (∑ k, A.p k * ρ k x)) =
      fun x => ∑' k, ENNReal.ofReal (A.p k) * ENNReal.ofReal (ρ k x) := by
    funext x
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg (A.positive k).le (hρ k x))]
    simp [ENNReal.ofReal_mul (A.positive _).le]
  have htsum : (fun x => ∑' k, ENNReal.ofReal (A.p k) * ENNReal.ofReal (ρ k x)) =
      ∑' k, fun x => ENNReal.ofReal (A.p k) * ENNReal.ofReal (ρ k x) := by
    funext x
    simp only [tsum_fintype, Finset.sum_apply]
  have hwd := withDensity_tsum (μ := volume)
    (f := fun k x => ENNReal.ofReal (A.p k) * ENNReal.ofReal (ρ k x))
    (fun k => (ENNReal.measurable_ofReal.comp (hmeas k)).const_mul (ENNReal.ofReal (A.p k)))
  rw [hfun, htsum, hwd]
  rw [Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    ENNReal.ofReal (A.p k) •
        (volume.withDensity (fun x => ENNReal.ofReal (ρ k x))) =
      volume.withDensity (ENNReal.ofReal (A.p k) • fun x => ENNReal.ofReal (ρ k x)) :=
        (withDensity_smul (ENNReal.ofReal (A.p k))
          (ENNReal.measurable_ofReal.comp (hmeas k))).symm
    _ = volume.withDensity (fun x => ENNReal.ofReal (A.p k) * ENNReal.ofReal (ρ k x)) := by
      congr 1

/-- Every component of a positive finite mixture is absolutely continuous with
respect to the mixture. -/
theorem Cloud.component_absolutelyContinuous_combine (A : Cloud ι d)
    (μ : ι → Measure (Space d)) (k : ι) : μ k ≪ A.combine μ := by
  intro s hs
  let t := toMeasurable (A.combine μ) s
  have hst : s ⊆ t := subset_toMeasurable _ _
  have htmeas : MeasurableSet t := measurableSet_toMeasurable _ _
  have hmt : (A.combine μ) t = 0 := by
    rw [measure_toMeasurable]
    exact hs
  have hle : ENNReal.ofReal (A.p k) * μ k t ≤ A.combine μ t := by
    rw [A.apply_combination μ htmeas]
    exact Finset.single_le_sum
      (f := fun j => ENNReal.ofReal (A.p j) * μ j t)
      (fun j hj => by positivity) (Finset.mem_univ k)
  have hzero : ENNReal.ofReal (A.p k) * μ k t = 0 := by
    apply le_antisymm
    · simpa [hmt] using hle
    · positivity
  by_contra hμ
  have hμt : μ k t = 0 := by
    by_contra hμt
    have hμpos : 0 < μ k t := lt_of_le_of_ne (by positivity) (Ne.symm hμt)
    have hp : 0 < ENNReal.ofReal (A.p k) := ENNReal.ofReal_pos.mpr (A.positive k)
    exact (ne_of_gt (ENNReal.mul_pos hp.ne' hμpos.ne')) hzero
  have hs0 : μ k s = 0 := by
    apply le_antisymm
    · rw [← hμt]
      exact measure_mono hst
    · positivity
  exact hμ hs0

/-- Integrability under a positive finite mixture implies integrability under
each component. -/
theorem Cloud.integrable_component_of_combine (A : Cloud ι d)
    (μ : ι → Measure (Space d)) {f : Space d → ℝ}
    (hf : Integrable f (A.combine μ)) (k : ι) : Integrable f (μ k) := by
  have hsum : ∀ j ∈ Finset.univ, Integrable f (ENNReal.ofReal (A.p j) • μ j) := by
    rw [Cloud.combine] at hf
    exact integrable_finsetSum_measure.mp hf
  have hj := hsum k (Finset.mem_univ k)
  exact (integrable_smul_measure
    (ne_of_gt (ENNReal.ofReal_pos.mpr (A.positive k))) ENNReal.ofReal_ne_top).mp hj

#print axioms Cloud.combine_densityMeasure
#print axioms Cloud.component_absolutelyContinuous_combine
#print axioms Cloud.integrable_component_of_combine

end
end Landau.Sharp
