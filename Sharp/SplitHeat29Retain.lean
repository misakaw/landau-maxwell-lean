module
public import Sharp.Coupon28Debit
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

variable {M p : Space d} {c u v : ℝ}

/-- Angular square in the distinguished row. Its first index is cold. -/
def axialBox (k : Fin d) (p : Space d) (c : ℝ) (f : Scalar d) (x : Space d) (i : Fin d) :=
  if i=k then 0 else (1/p k)*
    (rot i k (D k f) x - p k*((1/p i)*D i f x + c*x i/2))^2

theorem retain_right (hp : ∀ i, 0 < p i) (c : ℝ) (f : Scalar d) (x : Space d)
    (hi : i ≠ k) : axialBox k p c f x i ≤ face (star k) p c f x i k := by
  unfold face
  refine le_trans (b:= (1/p k)*(rot i k (D k f) x +
    Turn.offset p (Turn.linear (star k) p c f x) i k k)^2) ?_
    (Finset.single_le_sum (f:=fun j => (1/p j)*(rot i k (D j f) x +
        Turn.offset p (Turn.linear (star k) p c f x) i k j)^2)
      (fun j _ => mul_nonneg (one_div_pos.mpr (hp j)).le (sq_nonneg _))
      (Finset.mem_univ k))
  simp [axialBox,hi,Turn.offset,Turn.linear,star,off,Ne.symm hi,sub_eq_add_neg]

theorem retain_left (hp : ∀ i, 0 < p i) (c : ℝ) (f : Scalar d) (x : Space d)
    (hi : i ≠ k) : axialBox k p c f x i ≤ face (star k) p c f x k i := by
  refine (retain_right hp c f x hi).trans_eq ?_
  rw [decompose hp,decompose hp,add_right_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [rot_flip i k,neg_sq]

theorem retain_pair (hp : ∀ i, 0 < p i) (he : Level k p)
    (c : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) (i j : Fin d) :
    missing k i j * dirichlet p (rot i j f) x +
      (if j=k then axialBox k p c f x i else 0) +
      (if i=k then axialBox k p c f x j else 0) ≤ face (star k) p c f x i j := by
  by_cases hi : i=k
  · subst i
    by_cases hj : j=k
    · subst j
      simpa [missing,axialBox,off,star] using face_nonneg hp (star k) c f x k k
    simpa [missing,star,hj] using retain_left hp c f x hj
  by_cases hj : j=k
  · subst j
    simpa [missing,star,hi] using retain_right hp c f x hi
  simpa only [ite_eq_right hi,ite_eq_right hj,add_zero] using lower hp he c hf x i j

#print axioms retain_pair

end SplitHeat
end Dual
end
end Landau.Sharp
