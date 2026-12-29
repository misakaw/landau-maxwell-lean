module
public import Sharp.SplitHeat29Retain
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

def coldBox (k : Fin d) (p : Space d) (f : Scalar d) (x : Space d) :=
  ∑ i, ∑ j, missing k i j * dirichlet p (rot i j f) x

theorem retain_total (hp : ∀ i, 0 < p i) (he : Level k p) (c : ℝ)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    coldBox k p f x + 2*∑ i, axialBox k p c f x i ≤
      ∑ i, ∑ j, face (star k) p c f x i j := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => retain_pair hp he c hf x i j
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f:=fun i j => if i=k then axialBox k p c f x j else 0)] at hs
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  unfold coldBox
  linarith only [hs]

theorem local_retain (hd : 2 ≤ d) (hm : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (he : Level k p) (N : Space d) (c u : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    (1/order d)*(coldBox k p f x+2*∑ i, axialBox k p c f x i) -
      2*c*(Velocity.backward M f x - part (star k) M f x) ≤
    work M N p (force (star k) p c) c u f x + bill (star k) M N p c u (vSq x) := by
  refine le_trans ?_ (keep_work hd hm hp (star_diag k) N c u hf x)
  exact sub_le_sub (mul_le_mul_of_nonneg_left (retain_total hp he c hf x)
    (one_div_pos.mpr (order_pos hd)).le) le_rfl

theorem local_angular (hd : 2 ≤ d) (hm : ∀ i, 0 < M i) (hp : ∀ i, 0 < p i)
    (he : Level k p) (N : Space d) (c u : ℝ) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    debit k p c f x + (2/order d)*(∑ i, axialBox k p c f x i) ≤
    work M N p (force (star k) p c) c u f x + bill (star k) M N p c u (vSq x) := by
  refine le_trans ?_ (local_retain hd hm hp he N c u hf x)
  rw [defect hd k M hf]
  simp only [debit,coldBox,test,show 2*(c/2) = c by ring,mul_sub,Finset.sum_sub_distrib]
  apply le_of_eq
  ring

#print axioms local_retain
#print axioms local_angular

end SplitHeat
end Dual
end
end Landau.Sharp
