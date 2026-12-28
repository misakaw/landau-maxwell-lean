module
public import Sharp.ChordParabolic
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

theorem thermal_ode (d : ℕ) (t : ℝ) :
    HasDerivAt (thermalFactor d) (-relaxationRate d * thermalFactor d t) t := by
  rw [mul_comm]
  simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (-relaxationRate d)).exp)

theorem thermal_exp (d : ℕ) (t : ℝ) :
    (1+relaxationRate d*t)*thermalFactor d t ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (relaxationRate d*t))
    (thermalFactor_pos d t).le
  rwa [thermalFactor,← Real.exp_add,← add_mul,add_neg_cancel,zero_mul,
    Real.exp_zero,add_comm] at h

theorem drift_floor (hd : 2 ≤ d) (ht : 0 ≤ t) :
    2*t*thermalFactor d t ≤ driftWidth d t := by
  let L := relaxationRate d
  let f := fun s => driftWidth d s - 2*s*thermalFactor d s
  let g := fun s => 2*s*thermalFactor d s*(L-2)
  have h (s : ℝ) : HasDerivAt f (g s-2*f s) s := by
    apply ((drift_ode hd s).sub ((((hasDerivAt_id' s).const_mul 2)).mul
      (thermal_ode d s))).congr_deriv
    unfold f g L
    ring
  have hl : 0 ≤ L-2 := by unfold L; linarith [relaxationRate_ge_four hd]
  refine sub_nonneg.mp (positive_forcing (f := f) (g := g) (L := 2) ht
    (by simp [f,driftWidth_zero]) h (fun s hs => ?_))
  exact mul_nonneg (mul_nonneg (by positivity) (thermalFactor_pos _ _).le) hl

theorem fisher_floor (hd : 2 ≤ d) (ht : 0 ≤ t) :
    relaxationRate d * t^2 * thermalFactor d t ≤ fisherClock d t := by
  let L := relaxationRate d
  let f := fun s => fisherClock d s - L*s^2*thermalFactor d s
  let g := fun s => 2*(1-(1+L*s)*thermalFactor d s) +
    L*s^2*thermalFactor d s*(L-2)
  have h (s : ℝ) : HasDerivAt f (g s-2*f s) s := by
    apply ((fisherClock_hasDerivAt hd s).sub
      ((((hasDerivAt_id' s).pow 2).const_mul L).mul (thermal_ode d s))).congr_deriv
    unfold f g L
    norm_num
    ring
  have hl : 0 ≤ L-2 := by unfold L; linarith [relaxationRate_ge_four hd]
  have hp : 0 < L := relaxationRate_pos hd
  refine sub_nonneg.mp (positive_forcing (f := f) (g := g) (L := 2) ht
    (by simp [f,fisherClock_zero]) h (fun s _ => ?_))
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (thermal_exp d s)))
    (mul_nonneg (mul_nonneg (by positivity) (thermalFactor_pos _ _).le) hl)

theorem upper_floor (hd : 2 ≤ d) (ht : 0 ≤ t) :
    2*((d:ℝ)/order d)*t*thermalFactor d t ≤ upperWidth d t := by
  have h := order_pos hd
  have hf := fisher_floor hd ht
  have h₀ := relaxationRate_pos hd
  have h₁ := thermalFactor_pos d t
  have h₂ : 0 ≤ fisherClock d t := le_trans (by positivity) hf
  rw [upperWidth,band_expansion]
  linarith only [h₂,mul_le_mul_of_nonneg_left (drift_floor hd ht)
    (by positivity : 0 ≤ (d:ℝ)/order d)]

#print axioms fisher_floor
#print axioms upper_floor

end Chord

end
end Landau.Sharp
