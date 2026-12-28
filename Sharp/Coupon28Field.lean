module
public import Sharp.Coupon28Row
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

variable {L : Fin d → Space d} {M p : Space d}

theorem form_bound (hm : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (f : Scalar d) (x : Space d) (i : Fin d) :
    2*(1/p i)*M i*(D i (D i f) x)^2 + 2*(1/p i)*form 0 (D i f) x ≤
    2*(1/p i)*form M (D i f) x := by
  have h := mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun k => M k * (D k (D i f) x)^2)
      (fun k _ => mul_nonneg (hm k).le (sq_nonneg _)) (Finset.mem_univ i))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (one_div_pos.mpr (hp i)).le)
  simp only [form,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
  linear_combination h

theorem keep (hd : 2 ≤ d) (hm : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (hL : ∀ i, L i i = 0) (N : Space d) (c u : ℝ)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    2*c*part L M f x + 2*u*heat N f x + (1/order d)*(∑ i, ∑ j, face L p c f x i j) ≤
      gradWork M p (force L p c) f x + cost L M N p c u (vSq x) := by
  rw [all_faces hp]
  unfold part heat gradWork cost vSq
  simp only [commuted hd _ hf]
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum (a:=2*u),Finset.mul_sum (a:=2*(1/order d)),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hr := row_exact hp (hL i) c f x
  have hh := heat_square (a:=c*M i+u*N i) (g:=D i (D i f) x) (hm i) (hp i)
  linear_combination hr + hh + form_bound hm hp f x i

theorem keep_work (hd : 2 ≤ d) (hm : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (hL : ∀ i, L i i = 0) (N : Space d) (c u : ℝ)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    (1/order d)*(∑ i, ∑ j, face L p c f x i j) -
      2*c*(Velocity.backward M f x - part L M f x) ≤
      work M N p (force L p c) c u f x + bill L M N p c u (vSq x) := by
  have he : Velocity.backward M (quad (force L p c)) x =
      driftBill M (force L p c) (vSq x) := quad_L hd M _ x
  unfold work bill
  rw [he]
  linear_combination keep hd hm hp hL N c u hf x

#print axioms keep_work

end Turn

end Dual

end
end Landau.Sharp
