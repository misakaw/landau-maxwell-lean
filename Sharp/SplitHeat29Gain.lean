module
public import Sharp.SplitHeat29Adjust
public import Sharp.Drift28Gain
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

theorem gain_adjust (M : Space d) (u : ℝ) (w : Space d) (f : Scalar d) :
    Dual.gain (adjusted M u w) f = Dual.gain M f + ∑ i, w i/u * info f i := by
  have he (i : Fin d) :
      (∫ x, (tagScore id f (.inl i) x)^2 ∂law f) = info f i := by
    change (∫ x, (-D i f x)^2 ∂law f) = ∫ x, D i f x * D i f x ∂law f
    simp only [sq,neg_mul_neg]
  unfold Dual.gain scoreCost
  simp only [Channel,Fintype.sum_sum_type]
  simp only [weights,scaling,one_pow,div_one,adjusted,add_mul,Finset.sum_add_distrib,he]
  ring

variable {ι : Type*} [Fintype ι]

theorem gain_pool (M : Space d) {u : ℝ} (hu : 0 < u) (w : Space d)
    (B : Cloud ι d) (f : ι → Scalar d) :
    2*u * (∑ j, B.p j * Dual.gain (adjusted M u w) (f j)) =
      2*u * (∑ j, B.p j * Dual.gain M (f j)) +
        ∑ i, 2*w i * tagInfo B f i := by
  simp only [gain_adjust,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum,tagInfo]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

#print axioms gain_pool

end SplitHeat
end Dual
end
end Landau.Sharp
