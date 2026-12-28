module
public import Sharp.Arc28Unified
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

variable {A B : ℝ → Fin n → Point2 → ℝ} {C : ℝ → Fin n → Point2 → Point2}
    {V W : ℝ → Fin n → Point2}

theorem Regular.point_cap (h : Regular w (A x) (C x) (B x))
    {Q G : ℝ} {X : Point2} (hq : 1 ≤ Q) (hg : density w (A x) X ≤ G)
    (hs : ∀ i j, |C x i X j| ≤ Q) (ht : ∀ i, |B x i X| ≤ Q)
    (hd : ∀ i j, |D j (B x i) X| ≤ 9*Q)
    (hv : ∀ i j, |V x i j| ≤ Q) (hw : ∀ i j, |W x i j| ≤ Q) :
    |scoreDerivativePointwise w A V W C B (spatial w A B) x X| ≤ G*(26*Q^3) := by
  have hn := zero_le_one.trans hq
  have hp := h.pos X
  have ho (j : Fin 2) : |observedNegativeScore w A C x X j| ≤ Q := by
    rw [observedNegativeScore,abs_neg]
    exact bayes_cap hp (fun i => hs i j)
  have h₁ : |numerator w (A x) (fun i Y => dot2 (W x i) (observedNegativeScore w A C x Y)) X| ≤
      G*(2*Q*Q) :=
    sum_cap hp hg (fun i => dot_cap (hw i) ho)
  have h₂ : |numerator w (A x) (fun i Y =>
      B x i Y * dot2 (V x i) (observedNegativeScore w A C x Y)) X| ≤ G*(Q*(2*Q*Q)) := by
    apply sum_cap hp hg
    intro i
    rw [abs_mul]
    exact mul_le_mul (ht i) (dot_cap (hv i) ho) (abs_nonneg _) hn
  have h₃ : |numerator w (A x) (fun i Y => dot2 (V x i) (spatial w A B x Y)) X| ≤
      G*(2*Q*(11*Q^2)) :=
    sum_cap hp hg (fun i => dot_cap (hv i) (h.gradient_cap hq hs ht hd))
  unfold scoreDerivativePointwise
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg Q)]) (hp.pos.le.trans hg)

theorem averaged_tail (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) {G : ℝ} {X : Point2}
    (h : ∀ i, ‖R i X‖ ≤ G) : density w R X ≤ G := by
  calc
    _ ≤ ∑ i, w i*G := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h i)) (hw i)
    _ = G := by rw [← Finset.sum_mul,hm,one_mul]

#print axioms Regular.point_cap
#print axioms averaged_tail

end Bayes

end Arc

end
end Landau.Sharp
