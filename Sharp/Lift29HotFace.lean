module
public import Sharp.Lift29HotBoth
public import Sharp.SplitHeat29Flux
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

theorem joint_total (hp : ∀ i, 0 < p i) (he : Level k p) (c : ℝ)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    coldBox k p f x + 2*∑ i, both k p c f x i ≤
      ∑ i, ∑ j, face (star k) p c f x i j := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => two_le_pair hp he c hf x i j
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f:=fun i j => if i=k then both k p c f x j else 0)] at hs
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  unfold coldBox
  linarith only [hs]

theorem joint_retain (hd : 2 ≤ d) (hm : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (he : Level k p) (N : Space d) (c u : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    (1/order d)*(coldBox k p f x+2*∑ i, both k p c f x i) -
      2*c*(Velocity.backward M f x - part (star k) M f x) ≤
    work M N p (force (star k) p c) c u f x + bill (star k) M N p c u (vSq x) := by
  refine le_trans ?_ (keep_work hd hm hp (star_diag k) N c u hf x)
  exact sub_le_sub (mul_le_mul_of_nonneg_left (joint_total hp he c hf x)
    (one_div_pos.mpr (order_pos hd)).le) le_rfl

theorem joint_angular (hd : 2 ≤ d) (hm : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (he : Level k p) (N : Space d) (c u : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    debit k p c f x + (2/order d)*(∑ i, both k p c f x i) ≤
    work M N p (force (star k) p c) c u f x + bill (star k) M N p c u (vSq x) := by
  refine le_trans ?_ (joint_retain hd hm hp he N c u hf x)
  rw [defect hd k M hf]
  simp only [debit,coldBox,test,show 2*(c/2) = c by ring,mul_sub,Finset.sum_sub_distrib]
  apply le_of_eq
  ring

def reverseBoxes (k : Fin d) (p : Space d) (c : ℝ) (f : Scalar d) (x : Space d) :=
  ∑ i, axialBox i p c f x k

theorem reverse_poly (k : Fin d) (p : Space d) (c : ℝ) (hf : Poly n f) :
    Poly ((n+1)*2) (reverseBoxes k p c f) :=
  Poly.sum (F:=fun i x => axialBox i p c f x k) Finset.univ fun i _ =>
    axialBox_poly i k p c hf

theorem joint_bound (hd : 2 ≤ d) (hm : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (he : Level k p) (N : Space d) (c u : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    debit k p c f x + (2/order d)*(boxes k p c f x + reverseBoxes k p c f x) ≤
    work M N p (force (star k) p c) c u f x + bill (star k) M N p c u (vSq x) := by
  simpa only [both,boxes,reverseBoxes,Finset.sum_add_distrib] using
    joint_angular hd hm hp he N c u hf x

#print axioms joint_bound

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
