module
public import Sharp.SplitHeat29Charge
public import Sharp.Drift28End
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

variable {ι : Type*} [Fintype ι]

theorem pool_fee (B : Cloud ι d) (k : Fin d) (p : Space d) (c v : ℝ)
    (u : ι → Scalar d) :
    (∑ j, B.p j * fee k p c v (info (u j))) = fee k p c v (tagInfo B u) := by
  unfold fee tagInfo
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (∑ j, B.p j * (2/order d*(p k*(2*v*c)))) =
      2/order d*(p k*(2*v*c)) := by rw [← Finset.sum_mul,B.total,one_mul]
  conv_rhs =>
    rw [mul_add (p k),mul_add (2/order d),← he]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

#print axioms pool_fee

end SplitHeat
end Dual
end
end Landau.Sharp
