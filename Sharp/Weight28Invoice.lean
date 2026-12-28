module
public import Sharp.Energy28Project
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

def levy (L : Fin d → Space d) (M N T : Space d) (c u : ℝ) (i : Fin d) :=
  (c*M i+u*N i)^2 / (2*M i) + (1/order d)*c^2/2 * (∑ j, (L j i)^2 * T j) +
    2*u*c*((1/order d)*(∑ j, L j i * changeRate M T j) - drift L i * changeRate M T i)

theorem price_heat (L : Fin d → Space d) (M N p T : Space d) (c u : ℝ) :
    cost L M N p c u T = ∑ i, p i *
      ((c*M i+u*N i)^2 / (2*M i) + (1/order d)*c^2/2 * (∑ j, (L j i)^2*T j)) := by
  unfold cost rowSq
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem price_force (L : Fin d → Space d) (M p T : Space d) (c u : ℝ) :
    2*u*driftBill M (force L p c) T =
      ∑ i, p i * (2*u*c*((1/order d)*(∑ j, L j i * changeRate M T j) -
        drift L i * changeRate M T i)) := by
  rw [driftBill_alt]
  change 2*u * (∑ i, force L p c i * changeRate M T i) = _
  unfold force row
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem bill_levy (L : Fin d → Space d) (M N p T : Space d) (c u : ℝ) :
    bill L M N p c u T = ∑ i, p i * levy L M N T c u i := by
  rw [bill,price_heat,price_force,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold levy
  rw [← mul_add]

theorem switch_others (p v : Space d) :
    (∑ i, others p i * v i) = ∑ i, p i * others v i := by
  unfold others
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]

#print axioms bill_levy

end Dual

end
end Landau.Sharp
