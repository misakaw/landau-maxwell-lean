module
public import Sharp.SplitHeat29OrbitScalar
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

namespace Orbit

theorem sum_toll (k : Fin d) (T B q b : Space d) :
    (1/order d)*(∑ i, ∑ j, missing k i j *
      ((q j-q i)*(T i-T j)-b i*B i-b j*B j)) = -2*toll k T B q b := by
  let F := fun i j => missing k i j * (q i*(T i-T j)+b i*B i)
  have he : toll k T B q b = (1/order d)*(∑ i, ∑ j, F i j) := by
    unfold toll spread fraction
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F
    ring
  have hf (i j : Fin d) : missing k i j *
      ((q j-q i)*(T i-T j)-b i*B i-b j*B j) = -(F i j + F j i) := by
    unfold F
    rw [missing_symm k j i]
    ring
  simp only [hf,Finset.sum_neg_distrib,Finset.sum_add_distrib,he]
  rw [Finset.sum_comm (f:=fun i j => F j i)]
  ring

variable {ι : Type*} [Fintype ι]

theorem pool_toll {p : ι → ℝ} (k : Fin d) (q b : Space d) (T B : ι → Space d) :
    (∑ j, p j * toll k (T j) (B j) q b) = toll k (pool p T) (pool p B) q b := by
  unfold toll
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : spread k (pool p T) i = ∑ j, p j * spread k (T j) i := by
    simp only [spread,pool,← Finset.sum_sub_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [he]
  simp only [pool,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

#print axioms sum_toll
#print axioms pool_toll

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
