module

public import Landau.Weak
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

@[expose] public section

/-! A jointly measurable version of every density, constructed from the
weakly continuous path by ratios on closed balls. No measurability of
an arbitrary family of Radon--Nikodym representatives is presumed. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

namespace BallAverage
open Metric

def hat (r : ℝ) (n : ℕ) (x y : Space d) :=
  max (1 - max (dist y x - r) 0 * (n+1)) 0

theorem hat_bound (r : ℝ) (n : ℕ) (x y : Space d) : ‖hat r n x y‖ ≤ 1 := by
  have hp : 0 ≤ max (dist y x-r) 0 * (n+1) := by positivity
  rw [hat,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith only [hp]) zero_le_one

theorem hat_zero (r : ℝ) (n : ℕ) {x y : Space d} (he : 1/((n:ℝ)+1) ≤ dist y x - r) :
    hat r n x y = 0 := by
  refine max_eq_right (sub_nonpos.mpr ?_)
  exact (div_le_iff₀ (show (0:ℝ)<n+1 by positivity)).mp (he.trans (le_max_left _ _))

theorem compact_hat (r : ℝ) (n : ℕ) (x : Space d) : HasCompactSupport (hat r n x) := by
  refine HasCompactSupport.intro (isCompact_closedBall x (r+1/((n:ℝ)+1))) ?_
  intro y hy
  rw [mem_closedBall,not_le] at hy
  exact hat_zero r n (by linarith)

theorem limit_hat (r : ℝ) (x y : Space d) :
    Tendsto (fun n => hat r n x y) atTop (𝓝 ((closedBall x r).indicator (1 : Space d → ℝ) y)) := by
  by_cases hy : y ∈ closedBall x r
  · rw [indicator_of_mem hy,Pi.one_apply]
    simp only [hat,max_eq_right (sub_nonpos.mpr (mem_closedBall.mp hy)),zero_mul,sub_zero,
      max_eq_left zero_le_one]
    exact tendsto_const_nhds
  rw [indicator_of_notMem hy]
  rw [mem_closedBall,not_le] at hy
  have he := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.mpr hy)
  exact tendsto_const_nhds.congr' (he.mono fun n hn => (hat_zero r n hn.le).symm)

theorem cont_hat (r : ℝ) (n : ℕ) (x : Space d) : Continuous (hat r n x) := by
  unfold hat
  fun_prop

theorem pairing_limit [IsFiniteMeasure μ] (r : ℝ) (x : Space d) :
    Tendsto (fun n => pairing μ (hat r n x)) atTop (𝓝 (μ.real (closedBall x r))) := by
  rw [← integral_indicator_one measurableSet_closedBall]
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (cont_hat r n x).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (hat_bound r n x))
    (ae_of_all _ (limit_hat r x))

theorem pairing_cont [IsFiniteMeasure μ] (r : ℝ) (n : ℕ) :
    Continuous (fun x => pairing μ (hat r n x)) :=
  continuous_of_dominated (F := hat r n) (bound := fun _ => 1)
    (fun x => (cont_hat r n x).aestronglyMeasurable)
    (fun x => ae_of_all _ (hat_bound r n x)) (integrable_const _)
    (ae_of_all _ fun _ => by unfold hat; fun_prop)

theorem pairing_time (h : Weak ν) (r : ℝ) (n : ℕ) (x : Space d) :
    Continuous (fun t => pairing (ν (max 0 t)) (hat r n x)) := by
  exact (h.cont _ (cont_hat r n x) (compact_hat r n x)).comp_continuous
    (show Continuous (fun t : ℝ => max 0 t) by fun_prop)
    (fun t => show 0 ≤ max 0 t from le_max_left _ _)

theorem pairing_meas (h : Weak ν) (r : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × Space d => pairing (ν (max 0 p.1)) (hat r n p.2)) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun t x => pairing (ν (max 0 t)) (hat r n x)) (pairing_time h r n) ?_
  intro t
  let _ := h.finite (max 0 t) (le_max_left _ _)
  exact (pairing_cont (μ := ν (max 0 t)) r n).measurable

theorem ball_meas (h : Weak ν) (r : ℝ) :
    Measurable (fun p : ℝ × Space d => ν (max 0 p.1) (closedBall p.2 r)) := by
  have hi : Measurable (fun p : ℝ × Space d => (ν (max 0 p.1)).real (closedBall p.2 r)) := by
    apply measurable_of_tendsto_metrizable (pairing_meas h r)
    rw [tendsto_pi_nhds]
    intro p
    let _ := h.finite (max 0 p.1) (le_max_left _ _)
    exact pairing_limit r p.2
  convert hi.ennreal_ofReal using 1
  funext p
  symm
  let _ := h.finite (max 0 p.1) (le_max_left _ _)
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end BallAverage

end
end Landau.Velocity
