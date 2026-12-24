module

public import Landau.Polar

@[expose] public section

/-! The sum of squares of the rotation generators commutes with every
rotation. The proof is entirely in Cartesian coordinates, including
coincident indices. -/

namespace Landau.Velocity
open Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} (i j k l : Fin d) {f g : Space d → ℝ} (x : Space d)

theorem rot_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    rot i j (fun y => f y+g y) x = rot i j f x + rot i j g x := by
  unfold rot
  rw [D_add i x hf hg, D_add j x hf hg]
  ring

theorem rot_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    rot i j (fun y => f y-g y) x = rot i j f x - rot i j g x := by
  unfold rot
  rw [D_sub i x hf hg, D_sub j x hf hg]
  ring

theorem rot_const_mul (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    rot i j (fun y => c*f y) x = c * rot i j f x := by
  rw [rot_mul i j x contDiff_const hf]
  simp [rot,D_const]

theorem commutator (hf : ContDiff ℝ ∞ f) :
    rot i j (rot k l f) x - rot k l (rot i j f) x =
      ident d j k * rot i l f x - ident d j l * rot i k f x +
      (ident d i k * rot l j f x - ident d i l * rot k j f x) := by
  unfold rot ident
  simp (disch := fun_prop) only [D_sub,D_mul,D_coord]
  rw [D_comm j l x hf, D_comm j k x hf, D_comm i k x hf, D_comm i l x hf]
  simp only [eq_comm (a := k) (b := j),eq_comm (a := k) (b := i),
    eq_comm (a := l) (b := j),eq_comm (a := l) (b := i)]
  ring

def symOrder (f : Space d → ℝ) (x : Space d) (i j k l : Fin d) :=
  rot i j (rot k l f) x + rot k l (rot i j f) x

theorem double_commutator (hf : ContDiff ℝ ∞ f) :
    rot i j (rot i j (rot k l f)) x - rot k l (rot i j (rot i j f)) x =
      ident d j k * symOrder f x i j i l - ident d j l * symOrder f x i j i k +
      (ident d i k * symOrder f x i j l j - ident d i l * symOrder f x i j k j) := by
  have h₁ := commutator i j k l x (smooth_rot i j hf)
  have he := congrArg (fun u => rot i j u x) (funext fun y => commutator i j k l y hf)
  simp (disch := fun_prop) only [rot_sub,rot_add,rot_const_mul] at he
  unfold symOrder
  linarith only [h₁,he]

theorem casimir (hf : ContDiff ℝ ∞ f) :
    half (fun i j => rot i j (rot i j (rot k l f)) x -
      rot k l (rot i j (rot i j f)) x) = 0 := by
  simp_rw [fun i j => double_commutator i j k l x hf]
  rw [half_add]
  have ha : half (fun i j => ident d j k * symOrder f x i j i l -
      ident d j l * symOrder f x i j i k) = 0 := by
    unfold half
    simp only [Finset.sum_sub_distrib,ident,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,symOrder]
    simp [add_comm]
  have hb : half (fun i j => ident d i k * symOrder f x i j l j -
      ident d i l * symOrder f x i j k j) = 0 := by
    unfold half
    rw [Finset.sum_comm]
    simp only [Finset.sum_sub_distrib,ident,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,symOrder]
    simp [add_comm]
  rw [ha,hb,zero_add]

end
end Landau.Velocity
