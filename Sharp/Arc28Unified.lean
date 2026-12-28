module
public import Sharp.Arc28Parameters
public import Sharp.Arc28Finite
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

namespace Bayes

variable {n : ℕ} {w : Fin n → ℝ} {R T : Fin n → Point2 → ℝ} {S : Fin n → Point2 → Point2}

variable {X : Point2} {Q G : ℝ}

theorem dot_cap {X Y : Point2} {A B : ℝ}
    (ha : ∀ j, |X j| ≤ A) (hb : ∀ j, |Y j| ≤ B) :
    |dot2 X Y| ≤ 2*A*B := by
  have hh (j : Fin 2) : |X j*Y j| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul (ha j) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (ha j))
  rw [dot2,Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (hh 0) (hh 1)).trans_eq (by ring))

theorem bayes_cap (hp : TiltMixed.Positive w R X)
    (ht : ∀ i, |T i X| ≤ Q) : |posterior w R T X| ≤ Q := by
  rw [posterior_eq_sum_weights]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, posteriorWeight w R i X*Q := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hp.weights i)]
      exact mul_le_mul_of_nonneg_left (ht i) (hp.weights i)
    _ = Q := by rw [← Finset.sum_mul,posteriorWeight_sum w R X hp.pos.ne',one_mul]

theorem sum_cap (hp : TiltMixed.Positive w R X) (hd : density w R X ≤ G)
    (ht : ∀ i, |T i X| ≤ Q) : |numerator w R T X| ≤ G*Q := by
  rw [← reconstruct_numerator w R T X hp.pos.ne',abs_mul,abs_of_pos hp.pos]
  exact mul_le_mul hd (bayes_cap hp ht) (abs_nonneg _) (hp.pos.le.trans hd)

theorem Regular.gradient_cap (h : Regular w R S T) (hq : 1 ≤ Q)
    (hs : ∀ i j, |S i X j| ≤ Q) (ht : ∀ i, |T i X| ≤ Q)
    (hd : ∀ i j, |D j (T i) X| ≤ 9*Q) (j : Fin 2) :
    |grad (posterior w R T) X j| ≤ 11*Q^2 := by
  have hq₀ : 0 ≤ Q := zero_le_one.trans hq
  have hp := h.pos X
  have ha : |posterior w R (fun i X => -S i X j) X| ≤ Q :=
    bayes_cap hp (fun i => by rw [abs_neg]; exact hs i j)
  have hb : |posterior w R (fun i X => -S i X j*T i X) X| ≤ Q*Q := by
    apply bayes_cap hp
    intro i
    rw [abs_mul,abs_neg]
    exact mul_le_mul (hs i j) (ht i) (abs_nonneg _) hq₀
  have hc := bayes_cap (T:=fun i => D j (T i)) hp (fun i => hd i j)
  rw [grad,post_gradient h.pos h.smooth (fun i => (h.speed i).smooth) h.gradient]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hc hb))
    (mul_le_mul ha (bayes_cap hp ht) (abs_nonneg _) hq₀)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hq hq₀])

#print axioms Regular.gradient_cap

end Bayes

end Arc

end
end Landau.Sharp
