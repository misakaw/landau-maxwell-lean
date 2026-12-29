module
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Algebra.BigOperators.Expect
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace FrameLaw

open MeasureTheory TopologicalSpace
open scoped ENNReal BigOperators
variable {E Ω : Type*} [MeasurableSpace E] [Fintype Ω] [Nonempty Ω]

def empirical (F : Ω → E) : ProbabilityMeasure E :=
  ⟨(Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.sum (fun i => Measure.dirac (F i)), by
    constructor
    rw [smul_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,smul_eq_mul]
    simpa using ENNReal.inv_mul_cancel
      (show (Fintype.card Ω : ℝ≥0∞) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top (Fintype.card Ω))⟩

theorem empirical_test [MeasurableSingletonClass E] (F : Ω → E) (f : E → ℝ) :
    (∫ x, f x ∂(empirical F : Measure E)) = 𝔼 i, f (F i) := by
  change (∫ x, f x ∂((Fintype.card Ω : ℝ≥0∞)⁻¹ •
    Measure.sum (fun i => Measure.dirac (F i)))) = _
  rw [integral_smul_measure,Measure.sum_fintype,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp)),
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  simp

theorem empirical_subseq [TopologicalSpace E] [MetrizableSpace E]
    [CompactSpace E] [BorelSpace E] [SeparableSpace E]
    {W : ℕ → Type*} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (F : ∀ i, W i → E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : ProbabilityMeasure E,
      ∀ f : E → ℝ, Continuous f →
        Tendsto (fun i => 𝔼 u, f (F (φ i) u)) atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  let P (i : ℕ) := empirical (F i)
  obtain ⟨μ,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq (x:=P) (fun _ => mem_univ _)
  refine ⟨φ,hφ,μ,fun f hf => ?_⟩
  have he := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)
  change Tendsto (fun i => ∫ x, f x ∂(empirical (F (φ i)) : Measure E)) atTop
    (𝓝 (∫ x, f x ∂(μ : Measure E))) at he
  simpa only [empirical_test] using he

#print axioms empirical_subseq

end FrameLaw
end
end Landau.Sharp
