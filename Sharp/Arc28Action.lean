module
public import Sharp.Arc28Carry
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

namespace Slide

variable {n : ℕ} {w : Fin n → ℝ} {P : Fin n → Sym} {Y V : Fin n → Point2}

def observed (w : Fin n → ℝ) (P : Fin n → Sym) (Y : Fin n → Point2) (X : Point2) : Point2 :=
  fun k => -posterior w (kernel P Y) (fun i Z => (P i).score (Y i) Z k) X

def projectedWork (w : Fin n → ℝ) (P : Fin n → Sym) (Y V : Fin n → Point2) :=
  numerator w (kernel P Y) (fun i X => dot2 (V i) (observed w P Y X))

def action (w : Fin n → ℝ) (P : Fin n → Sym) (Y V : Fin n → Point2) :=
  ∫ X, projectedWork w P Y V X

theorem split (w : Fin n → ℝ) (P : Fin n → Sym) (Y V : Fin n → Point2)
    (i : Fin n) (X : Point2) :
    velocity w P Y (relative V i) X =
      velocity w P Y V X + dot2 (V i) (observed w P Y X) := by
  simp only [velocity,posterior_eq_sum_weights,rate,coeff,dot2,relative,Pi.sub_apply,
    Fin.sum_univ_two,observed,← Finset.sum_neg_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem drift_sum (h : Proper w P) (Y V : Fin n → Point2) (X : Point2) :
    ∑ i, drift w P Y V i 0 X =
      numerator w (kernel P Y) (rate P Y V) X + projectedWork w P Y V X := by
  have hp : 0 < density w (kernel P Y) X := h.lower Y X
  rw [← reconstruct_numerator _ _ _ X hp.ne']
  simp only [drift,move_zero,split,mul_add,Finset.sum_add_distrib,projectedWork,numerator,
    density,kernel,← Finset.sum_mul]
  rfl

theorem at_origin (h : Proper w P) (Y V : Fin n → Point2) :
    HasDerivAt (fun t => entropy w P (move Y V t)) (action w P Y V) 0 := by
  have hn := cancel h Y V
  have hi := integrable_finsetSum Finset.univ fun i _ => (differentiation h Y V i).1
  apply (drift_integral h Y V).congr_deriv
  have hh : projectedWork w P Y V = fun X =>
      (∑ i, drift w P Y V i 0 X)-numerator w (kernel P Y) (rate P Y V) X := by
    funext X
    rw [drift_sum h,add_sub_cancel_left]
  rw [action,hh,integral_sub hi hn.integrable,hn.value,sub_zero]

theorem derivative (h : Proper w P) (Y V : Fin n → Point2) (s : ℝ) :
    HasDerivAt (fun t => entropy w P (move Y V t)) (action w P (move Y V s) V) s := by
  have ht : HasDerivAt (fun t => t-s) 1 s := (hasDerivAt_id' s).sub_const s
  have hh := at_origin h (move Y V s) V
  rw [← sub_self s] at hh
  have hd := hh.comp (h:=fun t => t-s) s ht
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with t
  change entropy w P (move Y V t) = entropy w P (move (move Y V s) V (t-s))
  congr 1
  funext i
  simp only [move,sub_smul]
  abel

#print axioms derivative

end Slide

end Arc

end
end Landau.Sharp
