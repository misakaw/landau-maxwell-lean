module
public import Sharp.Coupon28Face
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

variable {L : Fin d → Space d} {p : Space d}

theorem strips (hL : L i i = 0) (p : Space d) (c : ℝ)
    (f : Scalar d) (x : Space d) :
    (∑ j, strip L p c f x i j) =
      ((1/p i)*D i f x)^2 * others p i +
      2*((1/p i)*D i f x)*(c*x i/2)*row L p i + (c*x i/2)^2*rowSq L p i -
      2*((1/p i)*D i f x)*(∑ j, rot i j (D j f) x) -
      2*(c*x i/2)*(∑ j, L i j*rot i j (D j f) x) := by
  rw [← off_sum]
  simp only [row,rowSq,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i=j
  · subst j
    simp [off,strip,hL,rot]
  simp only [off,strip,linear,ite_eq_right hi]
  ring

theorem row_exact (hp : ∀ i, 0 < p i) (hL : L i i = 0) (c : ℝ)
    (f : Scalar d) (x : Space d) :
    2*c*((1/order d)*x i*(∑ j, L i j*rot i j (D j f) x) - drift L i*x i*D i f x) +
      2*(1/order d)*(∑ j, strip L p c f x i j) =
      slope p i*(D i f x)^2 + 2*(1/p i)*D i f x*
        (2*D i f x-2*(1/order d)*(∑ j, rot i j (D j f) x)+force L p c i*x i) +
        (1/order d)*c^2/2*rowSq L p i*(x i)^2 := by
  have he : (1/p i)*p i = 1 := one_div_mul_cancel (hp i).ne'
  rw [strips hL]
  unfold slope force
  linear_combination (2*c*drift L i*x i*D i f x)*he

theorem all_faces (hp : ∀ i, 0 < p i) (L : Fin d → Space d) (c : ℝ)
    (f : Scalar d) (x : Space d) :
    (1/order d)*(∑ i, ∑ j, face L p c f x i j) =
      (∑ k, 2*(1/p k)*form 0 (D k f) x) +
      2*(1/order d)*(∑ i, ∑ j, strip L p c f x i j) := by
  simp only [decompose hp,Finset.sum_add_distrib,form,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,zero_add,half]
  rw [Finset.sum_comm (f:=fun i j => strip L p c f x j i)]
  have he : (∑ i, ∑ j, ∑ k, (1/p k)*(rot i j (D k f) x)^2) =
      ∑ k, (1/p k)*∑ i, ∑ j, (rot i j (D k f) x)^2 := by
    simp only [Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [he]
  have hs (k : Fin d) :
      2*(1/p k)*(1/order d*((∑ i, ∑ j, (rot i j (D k f) x)^2)/2)) =
      (1/order d)*((1/p k)*∑ i, ∑ j, (rot i j (D k f) x)^2) := by ring
  simp only [hs,← Finset.mul_sum]
  ring

#print axioms row_exact
#print axioms all_faces

end Turn

end Dual

end
end Landau.Sharp
