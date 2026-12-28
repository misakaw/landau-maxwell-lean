module
public import Sharp.Drift28Heat
public import Sharp.Energy28Labels
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Delta

theorem gain_offset (M : Space d) (u w : ℝ) (f : Scalar d) :
    Dual.gain (offset M u w) f = Dual.gain M f + w/u * ∑ i, info f i := by
  have he (i : Fin d) :
      (∫ x, (tagScore id f (.inl i) x)^2 ∂law f) = info f i := by
    change (∫ x, (-D i f x)^2 ∂law f) = ∫ x, D i f x * D i f x ∂law f
    simp only [sq,neg_mul_neg]
  unfold Dual.gain scoreCost
  simp only [Channel,Fintype.sum_sum_type]
  simp only [weights,scaling,one_pow,div_one,offset,add_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,he]
  ring

variable {ι : Type*} [Fintype ι]

theorem gain_pool (M : Space d) (u w : ℝ) (B : Cloud ι d) (f : ι → Scalar d) :
    (∑ j, B.p j * Dual.gain (offset M u w) (f j)) =
      (∑ j, B.p j * Dual.gain M (f j)) + w/u * (∑ i, tagInfo B f i) := by
  simp only [gain_offset,mul_add,Finset.sum_add_distrib,mul_left_comm (B.p _) (w/u),
    ← Finset.mul_sum]
  congr 2
  simp only [Finset.mul_sum,tagInfo]
  rw [Finset.sum_comm]

#print axioms gain_offset
#print axioms gain_pool

end Delta

end Dual

end
end Landau.Sharp
