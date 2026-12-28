module
public import Sharp.MomentLaw28Lyapunov
public import Sharp.TagLinear
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MomentLaw28

variable {d : ℕ}

def capRemainder (η R s : ℝ) : ℝ :=
  cappedExp η R s - cappedExp η R (2*R)

def capTest (η R : ℝ) : Space d → ℝ :=
  radialLift (d := d) (capRemainder η R)

theorem capRemainder_smooth (η R : ℝ) : ContDiff ℝ ∞ (capRemainder η R) := by
  exact (cappedExp_smooth η R).sub contDiff_const

theorem capTest_smooth (η R : ℝ) : ContDiff ℝ ∞ (capTest (d := d) η R) :=
  radialLift_smooth (capRemainder_smooth η R)

theorem capTest_compact (η R : ℝ) (hR : 0 < R) :
    HasCompactSupport (capTest (d := d) η R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space d) (Real.sqrt (2*R))) ?_
  intro x hx
  have hxne : capTest (d := d) η R x ≠ 0 := Function.mem_support.mp hx
  have hrad : r2 x ≤ 2*R := by
    by_contra h
    have hlarge : 2*R ≤ r2 x := le_of_not_ge h
    have hz := cappedExp_constant_on_outer (η := η) (R := R) hR hlarge
    apply hxne
    change radialLift (d := d) (capRemainder η R) x = 0
    simp [radialLift,capRemainder,hz]
  rw [Metric.mem_closedBall,dist_zero_right]
  have hsqrt : 0 ≤ Real.sqrt (2*R) := Real.sqrt_nonneg _
  have hsqrt2 : (Real.sqrt (2*R))^2 = 2*R := Real.sq_sqrt (by positivity)
  have hnorm2 : ‖x‖^2 ≤ (Real.sqrt (2*R))^2 := by
    rw [hsqrt2]
    exact (Walk.norm_sq x).trans hrad
  exact (sq_le_sq₀ (norm_nonneg x) hsqrt).mp hnorm2

theorem capRemainder_deriv_eq (η R : ℝ) :
    deriv (capRemainder η R) = deriv (cappedExp η R) := by
  exact deriv_sub_const_fun _

theorem capTest_backward_eq (η R : ℝ) (M : Fin d → ℝ) (x : Space d) :
    Landau.Velocity.backward M (capTest (d := d) η R) x =
      Landau.Velocity.backward M (radialLift (d := d) (cappedExp η R)) x := by
  change Landau.Velocity.backward M
      (radialLift (d := d) (capRemainder η R)) x = _
  rw [radialLift_backward M (capRemainder_smooth η R) x,
    radialLift_backward M (cappedExp_smooth η R) x,capRemainder_deriv_eq]

theorem capTest_backward_le {η R : ℝ} (hR : 0 < R)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (M : Fin d → ℝ)
    (hM : ∀ i, 0 ≤ M i ∧ M i ≤ 2) (x : Space d) :
    Landau.Velocity.backward M (capTest (d := d) η R) x ≤
      4*(d:ℝ)*η*cappedExp η R (r2 x) := by
  rw [capTest_backward_eq]
  exact cappedExp_backward_le R η hR hη hη' M hM x

theorem radialCap_le_twoR {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) :
    radialCap R s ≤ 2*R := by
  by_cases hsmall : s ≤ 2*R
  · exact (radialCap_le hs).trans hsmall
  · have hlarge : 2*R ≤ s := le_of_not_ge hsmall
    rw [radialCap_constant hR hlarge]
    exact radialCap_le (by positivity)

theorem cappedExp_bounds {η R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (x : Space d) :
    1 ≤ cappedExp η R (r2 x) ∧
      cappedExp η R (r2 x) ≤ Real.exp (2*η*R) := by
  have hs : 0 ≤ r2 x := r2_nonneg x
  have hcap0 : 0 ≤ radialCap R (r2 x) := radialCap_nonneg hs
  have hcap1 : radialCap R (r2 x) ≤ 2*R := radialCap_le_twoR hR hs
  constructor
  · rw [cappedExp]
    calc
      1 = Real.exp 0 := by simp
      _ ≤ Real.exp (η*radialCap R (r2 x)) :=
        Real.exp_le_exp.mpr (mul_nonneg hη hcap0)
  · rw [cappedExp]
    apply Real.exp_le_exp.mpr
    calc
      η*radialCap R (r2 x) ≤ η*(2*R) := mul_le_mul_of_nonneg_left hcap1 hη
      _ = 2*η*R := by ring

theorem cappedExp_integrable {η R : ℝ} (hR : 0 < R) (hη : 0 ≤ η)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] :
    Integrable (fun x => cappedExp η R (r2 x)) ν := by
  have hbound (x : Space d) :
      ‖cappedExp η R (r2 x)‖ ≤ Real.exp (2*η*R) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by norm_num) (cappedExp_bounds hR hη x).1)]
    exact (cappedExp_bounds hR hη x).2
  exact (integrable_const (Real.exp (2*η*R))).mono'
    ((cappedExp_smooth η R).comp smooth_r2).continuous.aestronglyMeasurable
    (ae_of_all _ hbound)

end MomentLaw28
end
end Landau.Sharp
