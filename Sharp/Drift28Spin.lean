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

namespace Delta

def lap (f : Scalar d) (x : Space d) := ∑ i, D i (D i f) x
def wave (i : Fin d) (f : Scalar d) (x : Space d) := ∑ j, rot i j (D j f) x
def mixed (i : Fin d) (f : Scalar d) (x : Space d) := wave i (D i f) x

@[fun_prop] theorem wave_smooth (i : Fin d) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (wave i f) := by
  unfold wave
  fun_prop

theorem wave_deriv (i : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    D i (wave i f) x = mixed i f x + lap f x - D i (D i f) x := by
  unfold mixed wave lap
  rw [D_sum i x _ (fun j => rot i j (D j f)) (by intros; fun_prop)]
  have he (j : Fin d) : D i (rot i j (D j f)) x =
      rot i j (D j (D i f)) x + D j (D j f) x - (if i=j then D i (D i f) x else 0) := by
    rw [D_rot i j i x (smooth_D j hf),
      show D i (D j f) = D j (D i f) from funext fun v => D_comm i j v hf]
    by_cases h : i=j
    · subst j; simp
    simp [h]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem mixed_zero (hf : ContDiff ℝ ∞ f) (x : Space d) :
    (∑ i, mixed i f x) = 0 := by
  let F := fun i j => rot i j (D j (D i f)) x
  have he (i j : Fin d) : F i j = - F j i := by
    unfold F
    rw [show D j (D i f) = D i (D j f) from funext fun v => D_comm j i v hf]
    unfold rot
    ring
  have hh : (∑ i, ∑ j, F i j) = -(∑ i, ∑ j, F i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he j i
  change (∑ i, ∑ j, F i j) = 0
  linarith only [hh]

theorem twice (hd : 2 ≤ d) (M : Space d) (i : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    Velocity.backward M (D i (D i f)) x - D i (D i (Velocity.backward M f)) x =
      4*D i (D i f) x - 2*(1/order d) * (2*mixed i f x + lap f x - D i (D i f) x) := by
  have he : (fun v => Velocity.backward M (D i f) v - D i (Velocity.backward M f) v) =
      fun v => 2*D i f v - 2*(1/order d)*wave i f v := funext fun v => commuted hd M hf v i
  have hD := congrArg (fun g : Scalar d => D i g x) he
  simp (disch := fun_prop) only [D_sub,D_mul,D_const,zero_mul,zero_add] at hD
  rw [wave_deriv i hf] at hD
  have hh := commuted hd M (smooth_D i hf) x i
  change _ = 2*D i (D i f) x - 2*(1/order d)*mixed i f x at hh
  linear_combination hh + hD

theorem commute (hd : 2 ≤ d) (M : Space d) (hf : Poly n f) (x : Space d) :
    Velocity.backward M (lap f) x - lap (Velocity.backward M f) x = 2*lap f x := by
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => twice hd M i hf.smooth x
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    mixed_zero hf.smooth,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hl : Velocity.backward M (lap f) x =
      ∑ i, Velocity.backward M (D i (D i f)) x :=
    congrFun (backward_total M (F:=fun i => D i (D i f)) Finset.univ
      (fun i => (hf.dx i).dx i)) x
  rw [hl]
  unfold lap at he ⊢
  rw [he]
  have hq := order_pos hd
  field_simp
  unfold order
  ring

#print axioms commute

end Delta

end Dual

end
end Landau.Sharp
