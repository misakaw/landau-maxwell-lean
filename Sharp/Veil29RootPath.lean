module
public import Sharp.Veil29GaussianBound
@[expose] public section
namespace Landau.Sharp
open Filter
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Differentiating a square-root density times a score difference. The
identity is stated in the form used to compare two mixture scores. -/
theorem sqrt_density_score_sub_hasDerivAt
    (d z : ℝ → ℝ) (target dDot zDot s : ℝ)
    (hd : HasDerivAt d dDot s) (hz : HasDerivAt z zDot s)
    (hdpos : 0 < d s) :
    HasDerivAt (fun q => Real.sqrt (d q) * (z q - target))
      (dDot / (2 * Real.sqrt (d s)) * (z s - target) +
        Real.sqrt (d s) * zDot) s := by
  have hroot : HasDerivAt (fun q => Real.sqrt (d q))
      (dDot / (2 * Real.sqrt (d s))) s := by
    have h := hd.sqrt hdpos.ne'
    exact h.congr_deriv (by simp)
  have hsub : HasDerivAt (fun q => z q - target) zDot s := hz.sub_const target
  exact hroot.mul hsub

end Veil29
end
end Landau.Sharp
