module

public import Landau.TimeEquation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! Dilation of the positive time axis for the quadratic collision equation. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {F G η : ℝ → ℝ} {k : ℝ}

theorem TimeTest.dilate (h : TimeTest η) (hk : 0 < k) :
    TimeTest (fun t => η (k⁻¹ * t)) := by
  refine ⟨h.smooth.comp (contDiff_const.mul contDiff_id),
    h.compact.comp_homeomorph (Homeomorph.mulLeft₀ k⁻¹ (inv_ne_zero hk.ne')),?_⟩
  intro t ht
  have hp : 0 < k⁻¹ * t := h.positive
    (tsupport_comp_subset_preimage η (continuous_const.mul continuous_id) ht)
  exact pos_of_mul_pos_right hp (inv_pos.mpr hk).le

theorem TimeTest.deriv_dilate (h : TimeTest η) (hk : 0 < k) (t : ℝ) :
    deriv (fun z => η (k⁻¹ * z)) (k*t) = deriv η t * k⁻¹ := by
  have hd := ((h.smooth.differentiable (by simp) (k⁻¹ * (k*t))).hasDerivAt).comp
    (k*t) ((hasDerivAt_id' (k*t)).const_mul k⁻¹)
  simpa only [Function.comp_def,mul_one,inv_mul_cancel_left₀ hk.ne'] using hd.deriv

theorem TimeEquation.dilate (h : TimeEquation F G) (hk : 0 < k) :
    TimeEquation (fun t => k * F (k*t)) (fun t => k^2 * G (k*t)) := by
  intro η hη
  let ψ := fun t => η (k⁻¹ * t)
  have hψ := hη.dilate hk
  have ht : Mean volume 0 (weakIntegrand F G ψ) :=
    (h _ hψ).of_restrict fun _ hx => hψ.zero_outside hx
  have hm : Mean volume 0 (fun t => k^2 * weakIntegrand F G ψ (k*t)) := by
    refine ⟨((integrable_comp_mul_left_iff _ hk.ne').mpr ht.integrable).const_mul _,?_⟩
    rw [integral_const_mul,Measure.integral_comp_mul_left,ht.value,smul_zero,mul_zero]
  have he : weakIntegrand (fun t => k * F (k*t)) (fun t => k^2 * G (k*t)) η =
      fun t => k^2 * weakIntegrand F G ψ (k*t) := by
    funext t
    unfold weakIntegrand ψ
    rw [hη.deriv_dilate hk,inv_mul_cancel_left₀ hk.ne']
    field_simp
  refine ⟨he.symm ▸ hm.integrable.integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => hη.zero_outside hx),he]
  exact hm.value

end
end Landau.Velocity
