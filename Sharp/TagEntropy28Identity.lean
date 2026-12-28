module
public import Sharp.TagEntropy28DPI
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open Landau.Velocity.Atom
variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The entropy gap between a finite mixture and its components is the
mixture-weighted relative entropy to the mixture. The hypotheses expose the
log-density integrability needed to justify the identity. -/
theorem Cloud.weighted_entropy_gap_eq_kl (A : Cloud ι d)
    (μₖ : ι → Measure (Space d)) (μ : Measure (Space d))
    (Hₖ : ι → ℝ) (H : ℝ) (gₖ : ι → Space d → ℝ) (g : Space d → ℝ)
    [∀ k, IsProbabilityMeasure (μₖ k)] [IsProbabilityMeasure μ]
    (hmix : μ = A.combine μₖ)
    (hHₖ : ∀ k, Hₖ k = ∫ x, gₖ k x ∂μₖ k)
    (hH : H = ∫ x, g x ∂μ)
    (hgₖ : ∀ k, Integrable (gₖ k) (μₖ k))
    (hg : ∀ k, Integrable g (μₖ k))
    (hac : ∀ k, μₖ k ≪ μ)
    (hllr : ∀ k, llr (μₖ k) μ =ᵐ[μₖ k] fun x => gₖ k x - g x) :
    (∑ k, A.p k * Hₖ k) - H =
      ∑ k, A.p k * (InformationTheory.klDiv (μₖ k) μ).toReal := by
  have hkl (k : ι) :
      (InformationTheory.klDiv (μₖ k) μ).toReal =
        ∫ x, gₖ k x ∂μₖ k - ∫ x, g x ∂μₖ k := by
    rw [InformationTheory.toReal_klDiv_of_measure_eq (hac k) (by simp)]
    rw [integral_congr_ae (hllr k), integral_sub (hgₖ k) (hg k)]
  have hkl' (k : ι) :
      (InformationTheory.klDiv (μₖ k) (A.combine μₖ)).toReal =
        ∫ x, gₖ k x ∂μₖ k - ∫ x, g x ∂μₖ k := by
    rw [← hmix]
    exact hkl k
  rw [hH, hmix]
  simp_rw [hHₖ]
  rw [A.integral_combination hg]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hkl' k]
  ring

#print axioms Cloud.weighted_entropy_gap_eq_kl

end
end Landau.Sharp
