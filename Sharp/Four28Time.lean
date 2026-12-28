module
public import Sharp.Line28Base
public import Sharp.HigherBeam28HeatScalar
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Four
open Delta Delta.Axes Line
variable {k : Fin 4} {T : ℝ}

def clock : Clock := ⟨heatPhi,heatRate⟩
def gauge : Gauge := ⟨heatH,heatVRate,0⟩

theorem clock_valid (hT : T ≤ 1) : clock.Valid T := by
  refine ⟨by norm_num [clock,heatPhi],fun t ht => ?_,fun t _ => ?_,?_⟩
  · change 0 < t-t^2/4
    nlinarith only [ht.1,mul_le_mul_of_nonneg_left (ht.2.trans hT) ht.1.le]
  · apply ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 4)).congr_deriv
    simp [clock,heatRate]
    ring
  change ContinuousOn (fun t : ℝ => 1-t/2) _
  fun_prop

theorem gauge_diff (t : ℝ) : HasDerivAt gauge.H (gauge.D t) t := by
  apply (((hasDerivAt_id' t).pow 3).const_mul (15/4:ℝ)).congr_deriv
  norm_num [gauge,heatVRate]
  ring

theorem gauge_pos (ht : 0 < t) : 0 < heatH t := by
  unfold heatH
  positivity

theorem clock_first :
    Tendsto (fun t => clock.u t/t) (𝓝[>] (0:ℝ)) (𝓝 1) :=
  Chord.first_limit (clock_valid (le_refl (1:ℝ))).initial
    (((clock_valid (le_refl (1:ℝ))).derivative 0 ⟨le_rfl,zero_le_one⟩).congr_deriv
      (by simp [clock,heatRate]))

theorem gauge_first :
    Tendsto (fun t => gauge.H t/t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  Chord.first_limit (by simp [gauge,heatH])
    ((gauge_diff 0).congr_deriv (by norm_num [gauge,heatVRate]))

theorem gauge_second :
    Tendsto (fun t => gauge.H t/t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ht.const_mul (15/4:ℝ)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hu
  have hp : 0 < t := hu
  change (15/4:ℝ)*t = (15/4)*t^3/t^2
  field_simp

#print axioms clock_valid
#print axioms gauge_second

end Four

end Dual

end
end Landau.Sharp
