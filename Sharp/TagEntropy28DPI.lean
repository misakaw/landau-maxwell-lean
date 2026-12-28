module
public import Sharp.TagBranchSolution28
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Landau.Velocity.Atom
variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {A : Cloud ι d} {μ ν : ι → Measure (Space d)}
variable [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]

/-- A common Markov channel contracts the weighted KL information of every
finite family of input laws relative to a common reference law. -/
theorem Cloud.weighted_kl_contract (κ : Kernel (Space d) (Space d))
    [IsMarkovKernel κ] :
    (∑ i, ENNReal.ofReal (A.p i) *
      InformationTheory.klDiv (κ ∘ₘ μ i) (κ ∘ₘ ν i)) ≤
    ∑ i, ENNReal.ofReal (A.p i) * InformationTheory.klDiv (μ i) (ν i) := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left
    (InformationTheory.klDiv_comp_right_le (μ := μ i) (ν := ν i) κ)
    (by positivity)

#print axioms Cloud.weighted_kl_contract

end
end Landau.Sharp
