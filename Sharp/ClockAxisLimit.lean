module
public import Sharp.ClockAxisJet
public import Sharp.ClockCoordinate
public import Sharp.ClockTangent
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


theorem clock_axis_integral (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) (a b : ℝ) :
    (∫ x in (0:ℝ)..1, (ClockJet.axisFull hd hs i).v a b x) =
      clockAxisMean μ i a b := by
  unfold clockAxisMean clockResponse
  simp_rw [ClockJet.axisFull_v]
  have hi : Continuous (fun x => Real.exp (clockAxisRate d a b*(x-1)) *
      clockAxisSource μ i a b x) :=
    Continuous.mul (by fun_prop) (clockAxisSource_cont μ i a b)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.intervalIntegrable 0 1),
    intervalIntegral.integral_const]
  simp

def clockAxisSpeed (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) (t : ℝ) :=
  ∫ x in (0:ℝ)..1, (ClockJet.axisFull hd hs i).m t t x

def clockCoordSpeed (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) (t : ℝ) :=
  (clockAxisSpeed hd hs i t + clockSpeedSq μ t) / d

theorem clock_coordinate_mixed (hd : 2 ≤ d) (hs : Standard μ) (i : Fin d) (ht : 0 < t) :
    Tendsto (fun z : ℝ × ℝ => clockRect (clockCoordinate μ i) t z.1 z.2)
      clockFilter (𝓝 (clockCoordSpeed hd hs i t)) := by
  have hh := (ClockJet.axisFull hd hs i).rect ht
  have he : (fun a b => ∫ x in (0:ℝ)..1, (ClockJet.axisFull hd hs i).v a b x) =
      clockAxisMean μ i := funext fun a => funext fun b => clock_axis_integral hd hs i a b
  rw [he] at hh
  have hd' := (clockDeficit_mixed hd hs ht).neg
  rw [neg_neg] at hd'
  refine ((hh.add hd').div_const (d:ℝ)).congr ?_
  intro z
  unfold clockRect clockCoordinate
  ring

variable [NeZero d]

theorem clockQuot_coord (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (i : Fin d) (ht : 0 < t) (hh : 0 < t+h) :
    (∫ p, (clockQuot E μ t h p i)^2 ∂E.P.prod μ) =
      clockRect (clockCoordinate μ i) t h h := by
  have hh' := clock_coordinate_mean E hv he hh hh i
  have ha := clock_coordinate_mean E hv he hh ht i
  have hb := clock_coordinate_mean E hv he ht hh i
  have ht' := clock_coordinate_mean E hv he ht ht i
  have hk := ((hh'.sub ha).sub (hb.sub ht')).div (h*h)
  rw [clockRect,← hk.value]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [clockQuot,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

/-- Squared speed of each individual coordinate of the physical coupling. -/
theorem clock_speed_coordinate (E : Experiment d) (hv : MomentFlow ν)
    (he : ν 0 = μ) (hs : Standard μ) (ht : 0 < t) {V : World d → Space d}
    (hm : ∀ i, MemLp (fun p => V p i) 2 (E.P.prod μ))
    (hl : ∀ i, Tendsto (fun h => ∫ p, (clockQuot E μ t h p i - V p i)^2 ∂E.P.prod μ)
      (𝓝[≠] (0:ℝ)) (𝓝 0)) (i : Fin d) :
    (∫ p, (V p i)^2 ∂E.P.prod μ) = clockCoordSpeed hv.dim hs i t := by
  have hu : Tendsto (fun x : ℝ => (x,x)) (𝓝[≠] (0:ℝ)) clockFilter :=
    tendsto_id.prodMk tendsto_id
  have hh := clock_event ht zero_lt_one
  have hp := scalar_speed_limit (w := fun h p => clockQuot E μ t h p i) (hm i)
    (hh.mono fun _ h => clockQuot_mem E hv he ht h.2.1 i) (hl i)
  refine tendsto_nhds_unique hp (((clock_coordinate_mixed hv.dim hs i ht).comp hu).congr' ?_)
  filter_upwards [hh] with h h'
  exact (clockQuot_coord E hv he i ht h'.2.1).symm

#print axioms clock_speed_coordinate

end
end Landau.Sharp
