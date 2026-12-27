module
public import Sharp.ChordSplit
public import Mathlib.Analysis.Calculus.LHopital
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

theorem first_limit {f : ℝ → ℝ} {c : ℝ} (hz : f 0 = 0) (h : HasDerivAt f c 0) :
    Tendsto (fun t => f t / t) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  refine (h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).congr' ?_
  filter_upwards with t
  simp only [zero_add,hz,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem quadratic_limit {f g : ℝ → ℝ} {c : ℝ} (hz : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : g 0 = 0) (h : HasDerivAt g (2*c) 0) :
    Tendsto (fun t => f t / t^2) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  have h₁ : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [hz] using (hd 0).continuousAt.continuousWithinAt
      (s := Ioi 0) |>.tendsto
  have h₂ : Tendsto (fun t => t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (show Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := g) (g' := fun x => 2*x)
    (Eventually.of_forall hd) (Eventually.of_forall fun x => ?_) ?_ h₁ h₂ ?_
  · simpa using! (hasDerivAt_id' x).pow 2
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have : 0 < x := hx
    positivity
  have hn := (first_limit hg h).div_const 2
  rw [show 2*c/2 = c by ring] at hn
  exact hn.congr' (Eventually.of_forall fun _ => by dsimp; ring)

theorem fisher_slope (hd : 2 ≤ d) :
    Tendsto (fun t => fisherClock d t / t^2) (𝓝[>] (0:ℝ)) (𝓝 (relaxationRate d)) := by
  apply quadratic_limit (g := fun x => 2 * ((1 - thermalFactor d x) - fisherClock d x))
    (fisherClock_zero d) (fisherClock_hasDerivAt hd)
  · simp [thermalFactor,fisherClock_zero]
  apply (((((hasDerivAt_id' (0:ℝ)).const_mul (-relaxationRate d)).exp).const_sub 1).sub
    (fisherClock_hasDerivAt hd 0) |>.const_mul 2).congr_deriv
  simp [thermalFactor,fisherClock_zero]

theorem gap_slope (hd : 2 ≤ d) :
    Tendsto (fun t => (driftWidth d t - angularWidth d t)/t^2)
      (𝓝[>] (0:ℝ)) (𝓝 (relaxationRate d/2)) := by
  have hd' : damp d-2 = relaxationRate d/2 := by
    have := order_pos hd
    unfold damp relaxationRate
    field_simp
    unfold order
    ring
  apply quadratic_limit (f := fun x => driftWidth d x - angularWidth d x)
    (g := fun x => damp d*angularWidth d x - 2*driftWidth d x)
  · simp [driftWidth_zero,angularWidth_zero]
  · intro x
    apply ((drift_ode hd x).sub (angular_width_ode hd x)).congr_deriv
    ring
  · simp [driftWidth_zero,angularWidth_zero]
  apply (((angular_width_ode hd 0).const_mul (damp d)).sub
    ((drift_ode hd 0).const_mul 2)).congr_deriv
  simp only [driftWidth_zero,angularWidth_zero,thermalFactor,mul_zero,Real.exp_zero]
  linarith only [hd']

theorem upper_slope (hd : 2 ≤ d) :
    Tendsto (fun t => upperWidth d t / t) (𝓝[>] (0:ℝ)) (𝓝 (2*((d:ℝ)/order d))) := by
  apply first_limit (bandClock_zero _ _)
  apply (bandClock_hasDerivAt hd (δ := (d:ℝ)/order d) 0).congr_deriv
  simp [bandClock_zero,thermalFactor]

#print axioms fisher_slope
#print axioms gap_slope
#print axioms upper_slope

end Chord

end
end Landau.Sharp
