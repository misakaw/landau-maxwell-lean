module
public import Sharp.Turn28Commute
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

theorem grad_zero (hd : 2 ≤ d) {p : Space d} (hp : ∀ i, 0 < p i)
    (hf : ContDiff ℝ ∞ f) (x : Space d) : 0 ≤ gradWork 0 p 0 f x := by
  have hg (i : Fin d) : 0 ≤
      slope p i*(D i f x)^2 + 2*(1/p i)*D i f x*
        (2*D i f x-2*(1/order d)*(∑ j, rot i j (D j f) x)) +
        2*(1/order d)*(∑ j, (1/p j)*(rot i j (D j f) x)^2) := by
    have h := row_bound hd (L:=fun _ _ => 0) (i:=i) (z:=fun j => rot i j (D j f) x)
      hp rfl (by simp [rot]) (D i f x) 0 0
    simpa only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] using h
  have hk := retain_weighted hd (M:=0) (W:=fun i => 1/p i)
    (fun _ => le_rfl) (fun i => (one_div_pos.mpr (hp i)).le) f x
  simp only [Pi.zero_apply,mul_zero,zero_mul,zero_add] at hk
  have hh := Finset.sum_nonneg (s:=Finset.univ) fun i _ => hg i
  unfold gradWork
  simp only [commuted hd _ hf,Pi.zero_apply,zero_mul,add_zero]
  rw [Finset.sum_add_distrib] at hh ⊢
  exact hh.trans (add_le_add le_rfl hk)

theorem grad_heat (hd : 2 ≤ d) {M p : Space d} (hm : ∀ i, 0 ≤ M i)
    (hp : ∀ i, 0 < p i) (hf : ContDiff ℝ ∞ f) (x : Space d) (i j : Fin d) :
    2*(1/p j)*M i*(D i (D j f) x)^2 ≤ gradWork M p 0 f x := by
  let W := fun j i => 2*(1/p j)*M i*(D i (D j f) x)^2
  have hw (a b : Fin d) : 0 ≤ W a b :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (one_div_pos.mpr (hp a)).le)
      (hm b)) (sq_nonneg _)
  have hl : W j i ≤ ∑ k, ∑ l, W k l :=
    (Finset.single_le_sum (f:=W j) (fun k _ => hw j k) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f:=fun k => ∑ l, W k l)
        (fun k _ => Finset.sum_nonneg fun l _ => hw k l) (Finset.mem_univ j))
  refine hl.trans ((le_add_of_nonneg_right (grad_zero hd hp hf x)).trans (le_of_eq ?_))
  unfold gradWork
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [commuted hd _ hf,form,W,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
  simp only [mul_assoc,← Finset.mul_sum]
  ring

theorem turn_price (hd : 2 ≤ d) {M p : Space d} (hm : ∀ i, 0 < M i)
    (hp : ∀ i, 0 < p i) (hf : ContDiff ℝ ∞ f) (x : Space d) (i j : Fin d) (a : ℝ) :
    2*a*(2*(M i-M j)*D i (D j f) x) ≤ gradWork M p 0 f x +
      p j*(2*a*(M i-M j))^2/(2*M i) := by
  have hh := heat_square (g:=D i (D j f) x) (a:=2*a*(M i-M j)) (hm i) (hp j)
  linear_combination hh + grad_heat hd (fun k => (hm k).le) hp hf x i j

#print axioms grad_heat
#print axioms turn_price

end Dual

end
end Landau.Sharp
