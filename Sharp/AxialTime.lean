module
public import Sharp.AxialForcing
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Axial

def timeX (t : ℝ) := 1 - Real.exp (-t)

theorem timeX_deriv (t : ℝ) : HasDerivAt timeX (r (timeX t)) t := by
  convert ((hasDerivAt_id' t).neg.exp).const_sub 1 using 1
  · rfl
  simp [r, timeX]

theorem timeX_pos {t : ℝ} (ht : 0 < t) : 0 < timeX t :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem timeX_mono : Monotone timeX :=
  fun _ _ h => sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _

theorem derivativeP2 (t : ℝ) :
    HasDerivAt (fun t => P2 (timeX t)) (r (timeX t)*dP2 (timeX t)) t := by
  have h := timeX_deriv t
  have g := (((h.const_mul (22:ℝ)).const_sub (31/5:ℝ)).add
    ((h.pow 2).const_mul (46:ℝ))).sub ((h.pow 3).const_mul (49:ℝ))
  convert (h.pow 4).mul g using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, dP2, envelopeP2]
  ring

theorem derivativeQ2 (t : ℝ) :
    HasDerivAt (fun t => Q2 (timeX t)) (r (timeX t)*dQ2 (timeX t)) t := by
  have h := timeX_deriv t
  have g := (((h.const_mul (40:ℝ)).const_sub (11:ℝ)).add
    ((h.pow 2).const_mul (77:ℝ))).sub ((h.pow 3).const_mul (87:ℝ))
  convert (h.pow 3).mul g using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, dQ2, envelopeW2]
  ring

theorem derivativeP3 (t : ℝ) :
    HasDerivAt (fun t => P3 (timeX t)) (r (timeX t)*dP3 (timeX t)) t := by
  have h := timeX_deriv t
  have g := (((h.const_mul (535/100:ℝ)).const_sub (237/100:ℝ)).add
    ((h.pow 2).const_mul (67/10:ℝ))).sub ((h.pow 3).const_mul (6:ℝ))
  convert (h.pow 4).mul g using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, dP3, envelopeP3]
  ring

theorem derivativeQ3 (t : ℝ) :
    HasDerivAt (fun t => Q3 (timeX t)) (r (timeX t)*dQ3 (timeX t)) t := by
  have h := timeX_deriv t
  have g := (((h.const_mul (116/10:ℝ)).const_sub (464/100:ℝ)).add
    ((h.pow 2).const_mul (115/10:ℝ))).sub ((h.pow 3).const_mul (8:ℝ))
  convert (h.pow 3).mul g using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, dQ3, envelopeW3]
  ring

end Axial

end
end Landau.Sharp
