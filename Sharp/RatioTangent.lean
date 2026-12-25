module
public import Sharp.ExactCold

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem tangent_heat {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    heatRatio d t ≤ ((d:ℝ)/order d)*(1-2/order d*scale t) := by
  have hqpos : 0 < order d := order_pos (by omega)
  have hqtwo : (2:ℝ) ≤ order d := by
    unfold order
    have hdreal : (3:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  have hqne : order d ≠ 0 := hqpos.ne'
  have hqne' : (d:ℝ)-1 ≠ 0 := by simpa [order] using hqne
  let g : ℝ → ℝ := fun x => 1 - (2/order d)*scale x - Real.exp (-4*x/order d)
  have hgderiv (x : ℝ) : HasDerivAt g
      ((4/order d)*(Real.exp (-4*x/order d)-Real.exp (-2*x))) x := by
    have hlin : HasDerivAt (fun y : ℝ => -2*y) (-2) x := by
      convert (hasDerivAt_const x (-2)).mul (hasDerivAt_id x) using 1
      · funext y; simp
      · simp
    have hu : HasDerivAt (fun y : ℝ => Real.exp (-2*y))
        (-2*Real.exp (-2*x)) x := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-2*x)).comp x hlin
    have hs : HasDerivAt scale (2*Real.exp (-2*x)) x := by
      unfold scale
      convert (hasDerivAt_const x 1).sub hu using 1
      ring
    have hlin' : HasDerivAt (fun y : ℝ => -4*y/order d) (-4/order d) x := by
      convert ((hasDerivAt_const x (-4)).mul (hasDerivAt_id x)).div_const (order d) using 1
      · funext y; simp
      · simp
    have he : HasDerivAt (fun y : ℝ => Real.exp (-4*y/order d))
        ((-4/order d)*Real.exp (-4*x/order d)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-4*x/order d)).comp x hlin'
    convert ((hasDerivAt_const x 1).sub (hs.const_mul (2/order d))).sub he using 1
    simp
    field_simp [hqne]
    ring
  have hcont : ContinuousOn g (Icc 0 t) := by
    have hc : Continuous g := by
      dsimp [g, scale]
      fun_prop
    exact hc.continuousOn
  have hmono : MonotoneOn g (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
    · intro x hx
      exact (hgderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0:ℝ) t := interior_subset hx
      have hx0 : 0 ≤ x := hx'.1
      have harg : -2*x ≤ -4*x/order d := by
        apply (le_div_iff₀ hqpos).2
        nlinarith
      have hexp' : Real.exp (-2*x) ≤ Real.exp (-4*x/order d) := Real.exp_le_exp.mpr harg
      rw [(hgderiv x).deriv]
      exact mul_nonneg (div_nonneg (by norm_num) hqpos.le) (sub_nonneg.mpr hexp')
  have hzero : g 0 = 0 := by
    simp [g, scale]
  have hle : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hcore : Real.exp (-4*t/order d) ≤ 1-2/order d*scale t := by
    rw [hzero] at hle
    dsimp [g] at hle
    linarith
  have hratio : thermalFactor d t * Real.exp (2*t)^2 = Real.exp (-4*t/order d) := by
    rw [thermalFactor, relaxationRate, order]
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hqne']
    ring
  unfold heatRatio
  rw [hratio]
  exact mul_le_mul_of_nonneg_left hcore (div_nonneg (by exact_mod_cast (Nat.zero_le d)) hqpos.le)

end
end Landau.Sharp
