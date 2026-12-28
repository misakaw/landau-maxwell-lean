module
public import Sharp.Mask28Base
public import Sharp.Weight28ODE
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

def axis (k : Fin d) (a b : ℝ) (i : Fin d) := if i=k then a else b

variable {k : Fin d}

theorem axis_sum (k : Fin d) (a b : ℝ) : (∑ i, axis k a b i) = a + order d*b := by
  have he (i : Fin d) : axis k a b i = b + if i=k then a-b else 0 := by
    unfold axis
    split <;> ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,order]
  ring

theorem axis_others (k : Fin d) (a b : ℝ) (i : Fin d) :
    others (axis k a b) i = axis k (order d*b) (a+(order d-1)*b) i := by
  rw [others,axis_sum]
  unfold axis
  split <;> ring

theorem axis_loss (hd : 2 ≤ d) (k : Fin d) (a b : ℝ) :
    loss (axis k a b) =
      axis k (-4*a+2*b) (-2*Axial.n (order d)*b + 2*a/order d) := by
  have hq := order_pos hd
  funext i
  rw [loss,axis_others]
  unfold axis Axial.n
  split <;> field_simp
  ring

theorem star_sum (k i : Fin d) (a b : ℝ) :
    (∑ j, star k j i * axis k a b j) = axis k (order d*b) a i := by
  by_cases h : i=k
  · subst i
    have he (j : Fin d) : star k j k = off k j := by rw [star_symm];simp [star]
    simp_rw [he]
    rw [off_sum,axis_others]
    simp [axis]
  have he (j : Fin d) : star k j i * axis k a b j = if j=k then a else 0 := by
    by_cases hj : j=k
    · subst j; simp [star,axis,off,Ne.symm h]
    simp [star,h,hj]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [axis,h]

theorem star_count (k i : Fin d) : (∑ j, star k i j) = axis k (order d) 1 i := by
  have h := star_sum k i 1 1
  have he (j : Fin d) : star k j i * axis k 1 1 j = star k i j := by
    rw [star_symm]
    simp [axis]
  simpa only [he,mul_one] using h

theorem star_sq (k i j : Fin d) : (star k i j)^2 = star k i j := by
  unfold star off
  split_ifs <;> norm_num

theorem axis_drift (hd : 2 ≤ d) (k : Fin d) :
    drift (star k) = axis k 2 (Axial.n (order d)) := by
  have hq := order_pos hd
  funext i
  rw [drift,star_count]
  unfold axis Axial.n
  split <;> field_simp
  ring

#print axioms axis_loss
#print axioms axis_drift

end Dual

end
end Landau.Sharp
