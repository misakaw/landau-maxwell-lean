module
public import Sharp.ClockDistance
public import Sharp.ClockIntegrand
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


theorem clockDot_mixed (x y z : Space d) (h k : ℝ) :
    clockDot (h⁻¹ • (x-z)) (k⁻¹ • (y-z)) =
      (h*k)⁻¹ * (clockDot x y-clockDot x z-(clockDot z y-clockDot z z)) := by
  simp only [clockDot,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← Finset.sum_sub_distrib,
    Finset.mul_sum,mul_inv]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [NeZero d]

def clockQuot (E : Experiment d) (μ : Measure (Space d)) (t h : ℝ)
    (p : World d) : Space d :=
  h⁻¹ • (clockPosition E μ (t+h) p-clockPosition E μ t p)

theorem clockQuot_mem (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ht : 0 < t) (hh : 0 < t+h) (i : Fin d) :
    MemLp (fun p => clockQuot E μ t h p i) 2 (E.P.prod μ) :=
  ((clock_mem E hv he hh i).sub (clock_mem E hv he ht i)).const_mul h⁻¹

theorem clockQuot_cross (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    {k : ℝ} (ht : 0 < t) (hh : 0 < t+h) (hk : 0 < t+k) :
    (∫ p, clockDot (clockQuot E μ t h p) (clockQuot E μ t k p) ∂E.P.prod μ) =
      -clockRect (clockDeficit μ) t h k := by
  have hint {u v : ℝ} (hu : 0 < u) (hw : 0 < v) :
      Integrable (fun p => clockDot (clockPosition E μ u p) (clockPosition E μ v p))
        (E.P.prod μ) := clockDot_int (clock_mem E hv he hu) (clock_mem E hv he hw)
  simp_rw [clockQuot,clockDot_mixed]
  rw [integral_const_mul,integral_sub ((hint hh hk).sub' (hint hh ht))
    ((hint ht hk).sub' (hint ht ht)),integral_sub (hint hh hk) (hint hh ht),
    integral_sub (hint ht hk) (hint ht ht),clock_cross_moment E hv he hh hk,
    clock_cross_moment E hv he hh ht,clock_cross_moment E hv he ht hk,
    clock_cross_moment E hv he ht ht,clockRect]
  ring

theorem clockQuot_limit (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ht : 0 < t) :
    Tendsto (fun z : ℝ × ℝ => ∫ p, clockDot (clockQuot E μ t z.1 p)
      (clockQuot E μ t z.2 p) ∂E.P.prod μ) clockFilter (𝓝 (clockSpeedSq μ t)) := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  have hl := (clockDeficit_mixed hv.dim hs ht).neg
  rw [neg_neg] at hl
  refine hl.congr' ?_
  have hg := clock_event ht zero_lt_one
  unfold clockFilter
  filter_upwards [hg.prod_mk hg] with z hz
  exact (clockQuot_cross E hv he ht hz.1.2.1 hz.2.2.1).symm

#print axioms clockQuot_limit

end
end Landau.Sharp
