module
public import Sharp.Sway29Mark
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

variable {C : Fin n → (Mat d)} {Y : Fin n → Space d} {L M r : ℝ} {j : Fin d}
    {H : Fin n → ℝ} {z : Space d → ℝ}

theorem Proper.test_lp (h : Proper w C) (hz : Continuous z)
    (hm : Glide.Bound (Glide.quad (law w C Y) z) M) :
    MemLp z 2 (observed w C Y) := by
  rw [memLp_two_iff_integrable_sq hz.aestronglyMeasurable,observed,(h.dens Y).integrable_iff]
  have hi : Glide.Bound (law w C Y) 1 := ⟨h.integrable Y,(h.integral Y).le⟩
  refine ((hi.add hm).mono ((h.smooth Y).continuous.mul (hz.pow 2)).aestronglyMeasurable
    (fun X => mul_nonneg (h.pos Y X).le (sq_nonneg _)) ?_).int
  intro X
  simp only [Pi.mul_apply,Pi.pow_apply]
  have he : z X ^ 2 ≤ 1+z X ^ 4 := by linarith only [sq_nonneg (z X^2-1),sq_nonneg (z X)]
  exact (mul_le_mul_of_nonneg_left he (h.pos Y X).le).trans_eq (by unfold Glide.quad; ring)

theorem Proper.action_error (h : Proper w C)
    (hL : ∑ i, w i*(H i)^2 ≤ L) (hz : Continuous z)
    (hm : Glide.Bound (Glide.quad (law w C Y) z) M)
    (he : Glide.Bound (Glide.loss (law w C Y) (axialScore w C Y j) z) r) :
    (action w C Y (aim j H)-joint w C Y H z)^2 ≤ L*r := by
  let μ := observed w C Y
  let P := axialScore w C Y j
  let B := mark w C Y H
  obtain ⟨hb,hb'⟩ := h.mark_limit Y H
  have hp : MemLp (fun x => P x-z x) 2 μ := by
    have ht : Continuous (fun x => P x-z x) := (h.score_smooth Y j).continuous.sub hz
    rw [memLp_two_iff_integrable_sq ht.aestronglyMeasurable]
    exact (h.dens Y).integrable_iff.mpr he.int
  have ha : (∫ x, (P x-z x)^2 ∂μ) ≤ r := by
    rw [show μ = densityMeasure (law w C Y) from rfl,(h.dens Y).integral_formula]
    exact he.le
  have hi : Integrable (fun x => B x*z x) μ := hb.integrable_mul (h.test_lp hz hm)
  have hh : Integrable (fun x => B x*(P x-z x)) μ := hb.integrable_mul hp
  have hh' : (∫ x, B x*(P x-z x) ∂μ) + joint w C Y H z = action w C Y (aim j H) := by
    rw [h.action_joint,joint,joint]
    change (∫ x, B x*(P x-z x) ∂μ) + (∫ x, B x*z x ∂μ) = _
    rw [← integral_add hh hi]
    exact integral_congr_ae (ae_of_all _ fun x => by unfold B P; ring)
  rw [← hh',add_sub_cancel_right]
  exact (TiltMixed.pair_square hb hp).trans (mul_le_mul (hb'.trans hL) ha
    (integral_nonneg fun _ => sq_nonneg _) ((integral_nonneg fun _ => sq_nonneg _).trans
      (hb'.trans hL)))

#print axioms Proper.action_error

end Sway
end
end Landau.Sharp
