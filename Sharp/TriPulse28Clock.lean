module
public import Sharp.TriPulse28Mesh
public import Sharp.Pivot28FinitePaths
public import Sharp.TriMoment28QPath
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

open Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
variable {s : ℝ}

theorem exact_width (ht : 0 < t) (hs : Boost.inside t δ) :
    Pivot.scale t ∈ Ioc (0:ℝ) (77/1521) := by
  refine ⟨Pivot.scale_pos ht,?_⟩
  rw [Pivot.scale]
  nlinarith only [hs.1,sq_nonneg (Axial.timeX t-1/39)]

theorem instant_root (t : ℝ) :
    instant (Rotation.root (Pivot.scale t)) = t := by
  have hu : Pivot.scale t ≤ 1 := by
    rw [Pivot.scale_eq]; exact sub_le_self _ (Real.exp_pos _).le
  have hq := root_pow hu
  rw [Pivot.scale_eq,sub_sub_cancel] at hq
  have he := congrArg Real.log hq
  rw [Real.log_pow,Real.log_exp] at he
  rw [Pivot.scale_eq]
  unfold instant
  push_cast at he
  linarith only [he]

theorem instant_pos (hq : q ∈ Ico (1/2:ℝ) 1) : 0 < instant q :=
  mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg (by linarith only [hq.1]) hq.2)

theorem instant_small (hs : s ∈ Ioc (0:ℝ) (77/1521)) :
    instant (Rotation.root s) ≤ 1/2 := by
  have hq := root_band hs
  have hp : 0 < Rotation.root s := by linarith only [hq.1]
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at he
  have hx : (Rotation.root s)⁻¹ ≤ 77/76 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith only [hq.1])
  unfold instant
  linarith only [hx,he]

theorem twice (hs : s ∈ Ioc (0:ℝ) (77/1521)) : s ≤ 2*instant (Rotation.root s) := by
  have hp : 0 < Rotation.root s := by linarith only [(root_band hs).1]
  have hr := Real.log_le_sub_one_of_pos (pow_pos hp 4)
  rw [Real.log_pow,root_pow (show s ≤ 1 by linarith only [hs.2])] at hr
  unfold instant
  push_cast at hr
  linarith only [hr]

theorem root_tendsto :
    Tendsto (fun u => instant (Rotation.root u)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have he : Rotation.root 0 = 1 := by simp [Rotation.root]
  have hc : ContinuousAt (fun u => instant (Rotation.root u)) 0 :=
    continuousAt_const.mul (root_continuous.continuousAt.log (by rw [he];norm_num))
  have hz : instant (Rotation.root 0) = 0 := by rw [he,instant,Real.log_one,mul_zero]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hr := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    rw [hz] at hr
    exact hr
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 77/1521)] with u hu
  exact instant_pos (grid_root hu).band

#print axioms exact_width
#print axioms twice
#print axioms root_tendsto

end TriPulse
end
end Landau.Sharp
