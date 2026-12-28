module
public import Sharp.Coupon28Fee
public import Sharp.Coupon28Poly
public import Sharp.Weight28Ready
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

namespace Turn

variable {k : Fin d} {p : Space d} {ι : Type*} [Fintype ι]
  {A : Cloud ι d} {T : ℝ} {C : ℝ → ℝ}

def adjustment (μ : Measure (Space d)) (k : Fin d) (p : Space d) (T t : ℝ) :=
  extra k (provision μ p T (Velocity.diagonal μ)) (Axial.r (Axial.timeX t)) t

theorem pool_provision (A : Cloud ι d) (p : Space d) (T t : ℝ) (i j : Fin d) :
    (∑ a, A.p a * provision A.start p T (vSq (A.z a)) i j t) =
      provision A.start p T (Velocity.diagonal A.start) i j t := by
  simp only [provision,A.diagonal_start,vSq,mul_add,Finset.sum_add_distrib,
    mul_left_comm (A.p _) (evolve _ _ _ _),← Finset.mul_sum,← Finset.sum_mul,A.total,one_mul]

theorem pool_extra (A : Cloud ι d) (k : Fin d) (p : Space d) (T t c : ℝ) :
    (∑ a, A.p a * extra k (provision A.start p T (vSq (A.z a))) c t) =
      extra k (provision A.start p T (Velocity.diagonal A.start)) c t := by
  simp only [extra,mul_left_comm (A.p _) (1/order d),← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pool_provision]
  simp only [mul_left_comm (A.p _) (missing _ _ _),mul_left_comm (A.p _) ((c/2)^2),
    ← Finset.mul_sum]

def due (μ : Measure (Space d)) (k : Fin d) (p : Space d) (T t : ℝ) :=
  (track μ (star k) p T).charge t (clockTemp μ t) + adjustment μ k p T t

theorem costs [NeZero d] (hv : MomentFlow ν) (he : ν 0 = A.start)
    (h₀ : 0 ≤ C 0) (hc : ContinuousOn C (Icc 0 T))
    (hr : ∀ t ∈ Ioc 0 T, ∃ r, HasDerivAt C r t ∧ due A.start k p T t ≤ r) :
    Costs (track A.start (star k) p T) k T A.p (tagFlow A)
      (fun a => provision A.start p T (vSq (A.z a))) C := by
  refine ⟨h₀,hc,fun t ht => ?_⟩
  obtain ⟨r,hr',hh⟩ := hr t ht
  refine ⟨r,hr',?_⟩
  simp only [mul_add,Finset.sum_add_distrib]
  rw [pool_extra]
  unfold Scheme.charge
  rw [pooled_bill A.total (fun a => Velocity.diagonal (tagFlow A a t)),tag_pool hv he ht.1]
  exact hh

#print axioms costs

end Turn

end Dual

end
end Landau.Sharp
