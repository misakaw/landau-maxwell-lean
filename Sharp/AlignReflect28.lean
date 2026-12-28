module
public import Sharp.AlignOrthogonal28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

theorem dot_swap (x y : Space d) : vdot x y = vdot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_sum (x y w : Space d) : vdot x (y+w) = vdot x y + vdot x w := by
  simp only [vdot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem dot_diff (x y w : Space d) : vdot x (y-w) = vdot x y - vdot x w := by
  simp only [vdot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem dot_scale (x y : Space d) (c : ℝ) : vdot x (c • y) = c*vdot x y := by
  simpa only [one_smul,one_mul] using vdot_smul x y 1 c

theorem dot_left (x y : Space d) (c : ℝ) : vdot (c • x) y = c*vdot x y := by
  rw [dot_swap,dot_scale,dot_swap y x]

def reflect (n x : Space d) := x - (2*vdot n x/r2 n) • n

theorem reflect_invol {n : Space d} (hn : 0 < r2 n) : Function.Involutive (reflect n) := by
  intro x
  have he : vdot n (reflect n x) = -vdot n x := by
    rw [reflect,dot_diff,dot_scale,vdot_self]
    field_simp
    ring
  rw [reflect,he,reflect,mul_neg,neg_div,neg_smul,sub_neg_eq_add,sub_add_cancel]

theorem reflect_dot {n : Space d} (hn : 0 < r2 n) (x y : Space d) :
    vdot (reflect n x) (reflect n y) = vdot x y := by
  rw [reflect,reflect,dot_diff,dot_scale,dot_swap,dot_diff,dot_scale,
    dot_swap (x - _) n,dot_diff,dot_scale,vdot_self,dot_swap y n,dot_swap y x]
  field_simp
  ring

def reflectLinear (n : Space d) (hn : 0 < r2 n) : Space d ≃ₗ[ℝ] Space d where
  toFun := reflect n
  invFun := reflect n
  left_inv := reflect_invol hn
  right_inv := reflect_invol hn
  map_add' x y := by
    simp only [reflect,dot_sum,mul_add,add_div,add_smul]
    abel
  map_smul' c x := by
    change reflect n (c • x) = c • reflect n x
    rw [reflect,dot_scale,reflect,smul_sub,smul_smul]
    rw [show 2*(c*vdot n x)/r2 n = c*(2*vdot n x/r2 n) by ring]

def reflector (n : Space d) (hn : 0 < r2 n) : Space d ≃L[ℝ] Space d :=
  (reflectLinear n hn).toContinuousLinearEquiv

theorem reflector_orthogonal {n : Space d} (hn : 0 < r2 n) :
    Orthogonal (reflector n hn) :=
  reflect_dot hn

#print axioms reflector_orthogonal

end Align

end
end Landau.Sharp
