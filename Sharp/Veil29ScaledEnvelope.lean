module
public import Sharp.Veil29GeneralMoments
public import Landau.GaussianL1
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Scale invariance of the Gaussian envelope integral. -/
theorem scale_gauss_envelope_integral (w : ℝ) (hw : 0 < w) :
    ∫ x : Space 1, gauss (d := 1) (w^2) x *
      ((x 0 / w)^2 * envelope ((x 0 / w)^2)) = 423 / 32 := by
  let F : Space 1 → ℝ := fun x => (x 0 / w)^2 * envelope ((x 0 / w)^2)
  rw [gaussian_substitution (sq_pos_of_pos hw) F]
  have hsqrt : Real.sqrt (w^2) = w := Real.sqrt_sq hw.le
  have hfun : (fun y : Space 1 => gauss (d := 1) 1 y * F (Real.sqrt (w^2) • y)) =
      fun y => y 0 ^ 2 * envelope (y 0 ^ 2) * gauss (d := 1) 1 y := by
    funext y
    simp only [F, Pi.smul_apply, smul_eq_mul, hsqrt]
    field_simp [hw.ne']
  rw [hfun]
  exact mean_gauss_scale_envelope_1d.value

end Veil29
end
end Landau.Sharp
