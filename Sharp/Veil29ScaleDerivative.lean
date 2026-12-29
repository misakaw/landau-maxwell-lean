module
public import Sharp.Veil29FinitePath
public import Landau.Gaussian
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Filter Topology
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- A one-dimensional Gaussian component along a positive standard-deviation
path has logarithmic path speed `δ/w * ((x/w)^2-1)`. -/
theorem scale_gauss_hasDerivAt
    (w : ℝ → ℝ) (δ t : ℝ) (x : Space 1)
    (hw : HasDerivAt w δ t) (hwpos : 0 < w t) :
    HasDerivAt (fun q => gauss (d := 1) (w q ^ 2) x)
      (gauss (d := 1) (w t ^ 2) x *
        (δ / w t) * ((x 0 / w t) ^ 2 - 1)) t := by
  let K : ℝ := (Real.sqrt (Real.pi * 2))⁻¹
  have hpos : ∀ᶠ q in 𝓝 t, 0 < w q := hw.continuousAt.eventually (lt_mem_nhds hwpos)
  have hkernel (q : ℝ) (hq : 0 < w q) :
      gauss (d := 1) (w q ^ 2) x =
        K * ((w q)⁻¹ * Real.exp (-(r2 x) / (2 * (w q) ^ 2))) := by
    have hroot : Real.sqrt (Real.pi * (2 * (w q) ^ 2)) =
        Real.sqrt (Real.pi * 2) * w q := by
      have harg : Real.pi * (2 * (w q) ^ 2) = (w q)^2 * (Real.pi * 2) := by ring
      rw [harg, Real.sqrt_mul (sq_nonneg (w q)), Real.sqrt_sq hq.le]
      ring
    change (Real.sqrt (Real.pi * (2 * (w q) ^ 2)))⁻¹ ^ 1 *
        Real.exp (-(r2 x) / (2 * (w q) ^ 2)) = _
    rw [pow_one, hroot]
    have hsqrt : Real.sqrt (Real.pi * 2) ≠ 0 := by positivity
    dsimp [K]
    field_simp [hsqrt, ne_of_gt hq]
  have hInv : HasDerivAt (fun q => (w q)⁻¹) (-(δ / (w t)^2)) t := by
    have hi := hw.inv hwpos.ne'
    exact hi.congr_deriv (by field_simp)
  have hw2 : HasDerivAt (fun q => w q ^ 2) (2 * w t * δ) t := by
    have hm : HasDerivAt (fun q => w q * w q) (δ * w t + w t * δ) t := hw.mul hw
    convert hm using 1
    · funext q
      ring
    · ring
  have hinv2 : HasDerivAt (fun q => (w q ^ 2)⁻¹)
      (-(2 * w t * δ) / (w t ^ 2)^2) t := hw2.inv (pow_ne_zero 2 hwpos.ne')
  have harg : HasDerivAt (fun q => -(r2 x) / (2 * w q ^ 2))
      ((r2 x) * δ / (w t)^3) t := by
    have h := hinv2.const_mul (-(r2 x / 2))
    have hfun : (fun q => -(r2 x) / (2 * w q ^ 2)) =
        fun q => -(r2 x / 2) * (w q ^ 2)⁻¹ := by
      funext q
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    have hderiv : -(r2 x / 2) * (-(2 * w t * δ) / (w t ^ 2)^2) =
        (r2 x) * δ / (w t)^3 := by
      field_simp [hwpos.ne']
    have hev : (fun q => -(r2 x) / (2 * w q ^ 2)) =ᶠ[𝓝 t]
        fun q => -(r2 x / 2) * (w q ^ 2)⁻¹ :=
      Eventually.of_forall fun q => congrFun hfun q
    exact (h.congr_of_eventuallyEq hev).congr_deriv hderiv
  have hexp := harg.exp
  have hprod := (hInv.mul hexp).const_mul K
  have hEq : (fun q => gauss (d := 1) (w q ^ 2) x) =ᶠ[𝓝 t]
      fun q => K * ((w q)⁻¹ * Real.exp (-(r2 x) / (2 * (w q) ^ 2))) := by
    filter_upwards [hpos] with q hq
    exact hkernel q hq
  have hAt := hprod.congr_of_eventuallyEq hEq
  apply hAt.congr_deriv
  rw [hkernel t hwpos]
  dsimp [K]
  field_simp [hwpos.ne']
  rw [show r2 x = (x 0)^2 by simp [r2]]
  ring

/-- The component score derivative along the same scale path. -/
theorem scale_score_hasDerivAt
    (w : ℝ → ℝ) (δ t : ℝ) (x : Space 1)
    (hw : HasDerivAt w δ t) (hwpos : 0 < w t) :
    HasDerivAt (fun q => -(x 0) / (w q)^2)
      (2 * (x 0) * δ / (w t)^3) t := by
  have hw2 : HasDerivAt (fun q => (w q)^2) (2 * w t * δ) t := by
    have hm : HasDerivAt (fun q => w q * w q) (δ * w t + w t * δ) t := hw.mul hw
    convert hm using 1
    · funext q
      ring
    · ring
  have hi := hw2.inv (pow_ne_zero 2 hwpos.ne')
  have h := hi.const_mul (-(x 0))
  apply h.congr_deriv
  field_simp [hwpos.ne']

end Veil29
end
end Landau.Sharp
