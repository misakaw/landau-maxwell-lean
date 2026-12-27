module
public import Sharp.TagHeatIBP27
public import Landau.SmoothDatum
public import Landau.GaussianBackward
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {φ : Space d → ℝ}

theorem tag_D_shift (hφ : ContDiff ℝ ∞ φ) (v : Space d) (i : Fin d) :
    D i (fun x => φ (x+v)) = fun x => D i φ (x+v) := by
  funext x
  simpa only [sub_neg_eq_add] using D_translate i x (-v) hφ

def tagRotError (φ : Space d → ℝ) (y : Space d) (r : ℝ) (i j : Fin d)
    (z : Space d) :=
  rot i j (fun w => rot i j φ (y+r • w)) z +
    (y i * rot i j (fun w => D j φ (y+r • w)) z -
     y j * rot i j (fun w => D i φ (y+r • w)) z)

theorem tag_rot_error (hφ : ContDiff ℝ ∞ φ) (y z : Space d) (r : ℝ) (i j : Fin d) :
    rot i j (rot i j φ) (y+r • z) -
      rot i j (rot i j (fun u => φ (u+r • z))) y =
    tagRotError φ y r i j z := by
  have hg : ContDiff ℝ ∞ (fun u => φ (u+r • z)) := by fun_prop
  have hx (f : Space d → ℝ) (x : Space d) :
      rot i j f x = x i * D j f x - x j * D i f x := rfl
  rw [hx (rot i j φ),hx (rot i j (fun u => φ (u+r • z)))]
  unfold tagRotError
  rw [hx (fun w => rot i j φ (y+r • w)),
    hx (fun w => D j φ (y+r • w)),hx (fun w => D i φ (y+r • w))]
  simp only [D_rot i j _ _ hg,D_affine _ _ _ _ (smooth_rot i j hφ),
    D_affine _ _ _ _ (smooth_D j hφ),D_affine _ _ _ _ (smooth_D i hφ),D_rot i j _ _ hφ]
  simp only [rot,tag_D_shift hφ,tag_D_shift (smooth_D j hφ),tag_D_shift (smooth_D i hφ),
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem tag_mean_spin (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i j : Fin d) :
    Mean volume 0 (fun z : Space d => gauss 1 z * rot i j φ z) := by
  apply (mean_gaussPair 1 (smooth_rot i j hφ).continuous
    (compact_X (.inr (i,j)) hc)).change_value
  have he := spin_parts (i := i) (j := j) hφ (smooth_gauss 1) hc
  simp only [gauss_rot_zero,mul_zero,integral_zero,eq_neg_iff_add_eq_zero,zero_add] at he
  unfold gaussPair
  simpa only [mul_comm (gauss 1 _)] using he

theorem tag_mean_rot_error (hr : r ≠ 0) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (y : Space d) (i j : Fin d) :
    Mean volume 0 (fun z => gauss 1 z * tagRotError φ y r i j z) := by
  have hi := tag_mean_spin ((smooth_D i hφ).comp
    (show ContDiff ℝ ∞ (fun z => y+r • z) by fun_prop))
    (tag_gauss_compact (hc.fderiv_apply ℝ (e i)) y hr) i j
  have hj := tag_mean_spin ((smooth_D j hφ).comp
    (show ContDiff ℝ ∞ (fun z => y+r • z) by fun_prop))
    (tag_gauss_compact (hc.fderiv_apply ℝ (e j)) y hr) i j
  have hk : HasCompactSupport (rot i j φ) := compact_X (.inr (i,j)) hc
  have hrot := tag_mean_spin ((smooth_rot i j hφ).comp
    (show ContDiff ℝ ∞ (fun z => y+r • z) by fun_prop))
    (tag_gauss_compact hk y hr) i j
  refine ((hrot.add ((hj.scale (y i)).sub (hi.scale (y j)))).change_value (by ring)).congr ?_
  intro z
  simp only [tagRotError,Function.comp_def]
  ring

#print axioms tag_rot_error
#print axioms tag_mean_rot_error

end
end Landau.Sharp
