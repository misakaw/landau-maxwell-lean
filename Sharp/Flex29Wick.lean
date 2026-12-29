module
public import Sharp.Flex29Normalize
public import Sharp.ScoreMom28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix Filter Topology
open scoped Matrix MatrixOrder ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flex
variable {d : ℕ}

/-- Fourth-order contraction, keeping both orders of the last pair. -/
theorem wick (F : Fin d → Fin d → Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l *
      ((if i=j then 1 else 0)*(if k=l then 1 else 0)+
       (if i=k then 1 else 0)*(if j=l then 1 else 0)+
       (if i=l then 1 else 0)*(if j=k then 1 else 0))) =
    (∑ i, ∑ j, F i i j j)+(∑ i, ∑ j, F i j i j)+(∑ i, ∑ j, F i j j i) := by
  have h (i j k : Fin d) :
      (∑ l, F i j k l *
        ((if i=j then 1 else 0)*(if k=l then 1 else 0)+
         (if i=k then 1 else 0)*(if j=l then 1 else 0)+
         (if i=l then 1 else 0)*(if j=k then 1 else 0))) =
      (if i=j then F i j k k else 0)+(if i=k then F i j k j else 0)+
        (if j=k then F i j k i else 0) := by
    by_cases h₁ : i=j <;> by_cases h₂ : i=k <;> by_cases h₃ : j=k <;>
      simp [h₁,h₂,h₃,mul_add,mul_ite,Finset.sum_add_distrib]
  simp only [h,Finset.sum_add_distrib]
  have h' (i j : Fin d) : (∑ k, if i=j then F i j k k else 0) =
      if i=j then (∑ k, F i j k k) else 0 := by
    by_cases he : i=j <;> simp [he]
  simp [h']

#print axioms wick

end Flex
end
end Landau.Sharp
