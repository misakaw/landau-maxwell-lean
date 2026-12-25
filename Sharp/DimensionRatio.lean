module
public import Sharp.OffsetBound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000



/-- The upper denominator from the all-time estimate is asymptotically
optimal in relative error. -/
theorem dimensional_ratio (d : ℕ) (hd : 2 ≤ d) :
    1 + 1/(d:ℝ) ≤ Twin.bestConstant d/(d:ℝ) ∧
    Twin.bestConstant d/(d:ℝ) < 1 + 3/(d:ℝ) := by
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨hl,hu,h₃⟩ := offset_bounds hd
  rw [le_div_iff₀ hp,div_lt_iff₀ hp,add_mul,add_mul,div_mul_cancel₀ _ hp.ne',
    div_mul_cancel₀ _ hp.ne',one_mul]
  exact ⟨hl,hu.trans_lt h₃⟩

theorem sharp_ratio :
    Tendsto (fun d : ℕ => Twin.bestConstant d/(d:ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun d : ℕ => 1 + 3/(d:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := (3:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with d hd
    exact le_trans (le_add_of_nonneg_right (by positivity)) (dimensional_ratio d hd).1
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact (dimensional_ratio d hd).2.le

theorem planar_interval :
    (3:ℝ) ≤ Twin.bestConstant 2 ∧ Twin.bestConstant 2 ≤ 1+Real.sqrt 8 := by
  obtain ⟨hl,hu,_⟩ := offset_bounds (d := 2) le_rfl
  norm_num [offsetRoot,order] at hl hu
  constructor <;> linarith

#print axioms dimensional_ratio
#print axioms sharp_ratio
#print axioms planar_interval

end
end Landau.Sharp
