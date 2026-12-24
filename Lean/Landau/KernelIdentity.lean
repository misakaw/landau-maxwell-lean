module

public import Landau.WeakGauss

@[expose] public section

/-!
# Intertwining the backward Maxwell generator with Gaussian smoothing

The kernel is normalized in its first variable. This explains both
the factor r² on the diffusion coefficients and the added variance s.
-/

namespace Landau.Velocity
open MeasureTheory Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} (i j : Fin d) (x y : Space d) (r s : ℝ)

theorem DD_kernel_left :
    D i (D j (fun z => kernel r s z y)) x = D i (D j (gauss s)) (x-r • y) := by
  have he : D j (fun z => kernel r s z y) = fun z => D j (gauss s) (z-r • y) :=
    funext fun z => D_translate j z _ (smooth_gauss s)
  rw [he,D_translate i x _ (smooth_D j (smooth_gauss s))]

theorem DD_kernel_right :
    D i (D j (kernel r s x)) y = r^2 * D i (D j (fun z => kernel r s z y)) x := by
  have he : D j (kernel r s x) = fun z => -r * D j (gauss s) (x+(-r) • z) := by
    funext z
    rw [D_kernel_right,neg_smul,← sub_eq_add_neg]
    exact congrArg (-r * ·) (D_translate j x _ (smooth_gauss s))
  rw [he,D_mul i y contDiff_const (by fun_prop),D_const,
    D_affine i x y _ (smooth_D j (smooth_gauss s)),DD_kernel_left,neg_smul,← sub_eq_add_neg]
  ring

def skew (i j : Fin d) (x y : Space d) := x i * y j - x j * y i

theorem skew_rot : rot i j (skew i j x) y = -rot i j (fun z => skew i j z y) x := by
  unfold rot skew
  simp (disch := fun_prop) only [D_sub,D_mul,D_coord,D_const]
  by_cases he : i = j
  · subst j
    ring
  · simp only [he,Ne.symm he,ite_false,ite_true]
    ring

theorem rot_kernel_left :
    rot i j (fun z => kernel r s z y) x = (r/s)*skew i j x y * kernel r s x y := by
  unfold rot skew
  rw [D_kernel_left,D_kernel_left]
  ring

theorem rotrot_kernel :
    rot i j (rot i j (kernel r s x)) y =
      rot i j (rot i j (fun z => kernel r s z y)) x := by
  have h₁ : rot i j (kernel r s x) =
      fun w => (-(r/s)) * (skew i j x w * kernel r s x w) :=
    funext fun w => by rw [rot_kernel,rot_kernel_left]; ring
  have h₂ : rot i j (fun z => kernel r s z y) =
      fun w => (r/s) * (skew i j w y * kernel r s w y) :=
    funext fun w => by rw [rot_kernel_left]; ring
  have hx : ContDiff ℝ ∞ (fun z => skew i j z y) := by unfold skew; fun_prop
  have hy : ContDiff ℝ ∞ (skew i j x) := by unfold skew; fun_prop
  rw [h₁,h₂,rot_const_mul i j y _ (hy.mul (smooth_kernel_right x r s)),
    rot_const_mul i j x _ (hx.mul (smooth_kernel_left y r s)),rot_mul i j y hy
      (smooth_kernel_right x r s),rot_mul i j x hx (smooth_kernel_left y r s),skew_rot,rot_kernel]
  ring

theorem kernel_drift_component (hs : 0 < s) :
    -(y i * D i (kernel r s x) y) =
      s * D i (D i (fun z => kernel r s z y)) x + kernel r s x y +
      x i * D i (fun z => kernel r s z y) x := by
  have he : D i (fun z => kernel r s z y) =
      fun z => (-s⁻¹) * ((z i-r*y i) * kernel r s z y) :=
    funext fun z => by rw [D_kernel_left]; ring
  rw [D_kernel_right,he,D_mul i x contDiff_const (by fun_prop),D_const,
    D_mul i x (by fun_prop) (smooth_kernel_left y r s),
    D_sub i x (by fun_prop) contDiff_const,D_coord,D_const,ite_eq_left rfl,D_kernel_left]
  field_simp
  ring

theorem kernel_drift (hs : 0 < s) :
    -euler (kernel r s x) y = (∑ i, s * D i (D i (fun z => kernel r s z y)) x)
      + (d:ℝ)*kernel r s x y + euler (fun z => kernel r s z y) x := by
  unfold euler
  rw [← Finset.sum_neg_distrib]
  simp_rw [fun i => kernel_drift_component i x y r s hs]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem kernel_identity (M : Fin d → ℝ) (hs : 0 < s) :
    backward M (kernel r s x) y =
      generator (weights (smoothedCoeff M r s) (order d)) (fun z => kernel r s z y) x := by
  unfold backward generator
  rw [laplace_weights,laplace_weights,sub_eq_add_neg,kernel_drift x y r s hs]
  simp_rw [fun i => DD_kernel_right i i x y r s,fun i j => rotrot_kernel i j x y r s]
  simp only [smoothedCoeff,add_mul,Finset.sum_add_distrib,mul_assoc,
    mul_left_comm (r^2) (M _)]
  ring

end
end Landau.Velocity
