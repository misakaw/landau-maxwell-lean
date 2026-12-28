module
public import Sharp.Poly28Multi
public import Sharp.Transverse28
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

private theorem twice_rotate {f : Space d → ℝ} (i j k : Fin d)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    D k (D k (rot i j f)) x =
      rot i j (D k (D k f)) x +
        2*(if k=i then (1:ℝ) else 0)*D k (D j f) x -
        2*(if k=j then (1:ℝ) else 0)*D k (D i f) x := by
  have hfun : (fun z => D k (rot i j f) z) =
      (fun z => rot i j (D k f) z +
        (if k=i then (1:ℝ) else 0)*D j f z -
        (if k=j then (1:ℝ) else 0)*D i f z) := by
    funext z
    exact D_rot i j k z hf
  have hd := congrArg (fun g : Space d → ℝ => D k g x) hfun
  simp (disch := fun_prop) only [D_sub,D_add,D_mul,D_const,zero_mul,zero_add] at hd
  rw [D_rot i j k x (smooth_D k hf)] at hd
  rw [D_comm j k x hf,D_comm i k x hf] at hd
  nlinarith

private theorem laplace_rotate_terms {f : Space d → ℝ} (M : Fin d → ℝ)
    (i j : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    rot i j (fun y => coordinateLaplacian M f y) x =
      ∑ k, M k * rot i j (fun y => D k (D k f) y) x := by
  unfold rot coordinateLaplacian
  rw [D_sum j x Finset.univ (fun k y => M k * D k (D k f) y)
    (by intro k hk; fun_prop)]
  rw [D_sum i x Finset.univ (fun k y => M k * D k (D k f) y)
    (by intro k hk; fun_prop)]
  simp_rw [D_mul _ x contDiff_const (smooth_D _ (smooth_D _ hf)),D_const,
    zero_mul,zero_add]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem laplace_rotate (M : Space d) (i j : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    coordinateLaplacian M (rot i j f) x - rot i j (coordinateLaplacian M f) x =
      2*(M i-M j)*D i (D j f) x := by
  rw [laplace_rotate_terms M i j hf]
  unfold coordinateLaplacian
  rw [← Finset.sum_sub_distrib]
  have he (k : Fin d) : M k * D k (D k (rot i j f)) x -
      M k * rot i j (fun y => D k (D k f) y) x =
      (if k=i then 2*(M k*D k (D j f) x) else 0) -
      (if k=j then 2*(M k*D k (D i f) x) else 0) := by
    rw [twice_rotate i j k hf]
    split_ifs <;> ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [D_comm j i x hf]
  ring

theorem rotate_gap (M : Space d) (i j : Fin d) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    Velocity.backward M (rot i j f) x - rot i j (Velocity.backward M f) x =
      2*(M i-M j)*D i (D j f) x := by
  have he (f : Scalar d) : Velocity.backward M f =
      fun y => coordinateLaplacian M f y +
        (1/order d)*spinCasimir f y - Velocity.euler f y := by
    funext y
    unfold Velocity.backward
    rw [laplace_weights]
    rfl
  rw [he,he,rot_sub i j x (by fun_prop) (smooth_euler hf),
    rot_add i j x (by fun_prop) (by fun_prop),rot_const_mul i j x (1/order d) (by fun_prop),
    spinCasimir_rot_commute i j hf x,rot_euler i j hf x]
  linear_combination laplace_rotate M i j hf x

#print axioms rotate_gap

end Dual

end
end Landau.Sharp
