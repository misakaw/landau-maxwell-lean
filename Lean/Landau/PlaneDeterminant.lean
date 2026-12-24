module

public import Landau.RootPlane

@[expose] public section

/-! The plane Hessian determinant is a null Lagrangian.
The two third derivatives cancel at a common cutoff, before taking the limit. -/

namespace Landau.Velocity.FourierDomain
open MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ} {i j : Fin d} {g : Space d → ℝ} (h : FourierDomain i j g)
include h

theorem det_zero :
    (∫ x, D i (D i g) x * D j (D j g) x) = ∫ x, (D i (D j g) x)^2 := by
  have hu := smooth_D i h.smooth
  have hv := smooth_D j h.smooth
  have hf := vanish_D i (hu.mul (smooth_D j hv)) ((h.grad i).integrable_mul (h.hess j j))
  have hk := vanish_D j (hu.mul (smooth_D i hv)) ((h.grad i).integrable_mul (h.hess i j))
  have hm : Integrable (fun x => D i (D i g) x * D j (D j g) x) := (h.hess i i).integrable_mul (h.hess j j)
  have hn := (h.hess i j).integrable_sq
  apply sub_eq_zero.mp
  rw [← integral_sub hm hn]
  apply Vanishes.integral_zero _ (hm.sub' hn)
  apply (hf.sub hk).congr
  intro x
  rw [D_mul i x hu (smooth_D j hv),D_mul j x hu (smooth_D i hv),
    D_comm i j x hv,D_comm j i x h.smooth]
  ring

theorem laplace_energy :
    planeM i j g = 4 * ∫ x, ((D i (D i g) x - D j (D j g) x)^2 +
      (2 * D i (D j g) x)^2) := by
  have hi : Integrable (fun x => (D i (D i g) x + D j (D j g) x)^2) :=
    ((h.hess i i).add (h.hess j j)).integrable_sq
  have hm : Integrable (fun x => D i (D i g) x * D j (D j g) x) := (h.hess i i).integrable_mul (h.hess j j)
  have hn := (h.hess i j).integrable_sq
  have he : (fun x => (D i (D i g) x - D j (D j g) x)^2 + (2 * D i (D j g) x)^2) =
      fun x => (D i (D i g) x + D j (D j g) x)^2 -
        4*(D i (D i g) x * D j (D j g) x - (D i (D j g) x)^2) := by
    funext x
    ring
  rw [he,integral_sub hi ((hm.sub' hn).const_mul 4),integral_const_mul,
    integral_sub hm hn,h.det_zero,sub_self,mul_zero,sub_zero]
  rfl

end
end Landau.Velocity.FourierDomain
