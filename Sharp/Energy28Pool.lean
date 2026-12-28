module
public import Sharp.Energy28Compute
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

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

def pool (w : ι → ℝ) (H : ι → Space d) (i : Fin d) := ∑ k, w k * H k i

def changeRate (M T : Space d) (i : Fin d) :=
  M i - 2*T i + (1/order d)*others T i

def balance (M p q b I T B : Space d) (r : ℝ) :=
  ∑ i, ((1/p i) * (I i + 2*q i + (q i)^2*T i + (2*q i*b i+(b i)^2)*B i) -
    2*r*(q i * changeRate M T i - 2*b i*B i))

theorem pool_row (hs : ∑ k, w k = 1) (p r M H a b : ℝ) (I T B : ι → ℝ) :
    (∑ k, w k * rowValue p r M H a b (I k) (T k) (B k)) =
      rowValue p r M H a b (∑ k, w k * I k) (∑ k, w k * T k) (∑ k, w k * B k) := by
  have he (k : ι) : w k * rowValue p r M H a b (I k) (T k) (B k) =
      (1/p) * (w k*I k + (2*a)*w k + a^2*(w k*T k) + (2*a*b+b^2)*(w k*B k)) -
      2*r*((a*M)*w k + H*(w k*T k) - 2*b*(w k*B k)) := by unfold rowValue; ring
  simp only [he]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,hs,mul_one,rowValue]

theorem row_sum (M p q b I T B : Space d) (r : ℝ) :
    (∑ i, rowValue (p i) r (M i) ((1/order d)*others q i-2*q i) (q i) (b i)
      (I i) (T i) (B i)) = balance M p q b I T B r := by
  unfold balance changeRate rowValue
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [show (∑ i, (q i * M i + ((1/order d)*others q i-2*q i)*T i)) = _ from
    driftBill_alt M q T]

theorem balance_pool (hs : ∑ k, w k = 1) (M p q b : Space d)
    (I T B : ι → Space d) (r : ℝ) :
    (∑ k, w k * ∑ i, rowValue (p i) r (M i) ((1/order d)*others q i-2*q i) (q i) (b i)
      (I k i) (T k i) (B k i)) = balance M p q b (pool w I) (pool w T) (pool w B) r := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,← row_sum]
  exact Finset.sum_congr rfl fun i _ => pool_row hs _ _ _ _ _ _ (fun k => I k i)
    (fun k => T k i) (fun k => B k i)

#print axioms balance_pool

end Dual

end
end Landau.Sharp
