module
public import Sharp.TagEntropy28Identity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Landau.Velocity.Atom

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- Entropy gap contracts under a common Markov kernel, provided the two gaps
are represented by their finite mixture-weighted relative entropies. -/
theorem Cloud.entropy_gap_contract_of_common_kernel
    (A : Cloud ι d) (κ : Kernel (Space d) (Space d)) [IsMarkovKernel κ]
    (μa μb : ι → Measure (Space d)) (ma mb : Measure (Space d))
    (Ha Hb : ι → ℝ) (ha hb : ℝ)
    [∀ k, IsProbabilityMeasure (μa k)] [∀ k, IsProbabilityMeasure (μb k)]
    [IsProbabilityMeasure ma] [IsProbabilityMeasure mb]
    (hka : ∀ k, κ ∘ₘ μa k = μb k) (hkaMix : κ ∘ₘ ma = mb)
    (hfin : ∀ k, InformationTheory.klDiv (μa k) ma ≠ ⊤)
    (hgapA : (∑ k, A.p k * Ha k) - ha =
      ∑ k, A.p k * (InformationTheory.klDiv (μa k) ma).toReal)
    (hgapB : (∑ k, A.p k * Hb k) - hb =
      ∑ k, A.p k * (InformationTheory.klDiv (μb k) mb).toReal) :
    ha - hb ≤ (∑ k, A.p k * Ha k) - (∑ k, A.p k * Hb k) := by
  have hkl (k : ι) :
      InformationTheory.klDiv (μb k) mb ≤ InformationTheory.klDiv (μa k) ma := by
    rw [← hka k, ← hkaMix]
    exact InformationTheory.klDiv_comp_right_le (μ := μa k) (ν := ma) κ
  have hreal (k : ι) :
      (InformationTheory.klDiv (μb k) mb).toReal ≤
        (InformationTheory.klDiv (μa k) ma).toReal :=
    ENNReal.toReal_mono (hfin k) (hkl k)
  have hsum :
      (∑ k, A.p k * (InformationTheory.klDiv (μb k) mb).toReal) ≤
        ∑ k, A.p k * (InformationTheory.klDiv (μa k) ma).toReal := by
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (hreal k) (A.positive k).le
  linarith [hgapA, hgapB, hsum]

#print axioms Cloud.entropy_gap_contract_of_common_kernel

end
end Landau.Sharp
