module
public import Sharp.Arch29Warp
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}

theorem time_diff (hξ : ξ ∈ Ioo (0:ℝ) 1) : ContDiffAt ℝ 1 time ξ := by
  have hp := (sub_pos.mpr hξ.2).ne'
  unfold time
  fun_prop (disch := exact hp)

theorem clock_diff (hξ : ξ ∈ Ioo (0:ℝ) 1) (d : ℕ) :
    ContDiffAt ℝ 1 (fun r => clock (beta d) (time r)) ξ := by
  have h := time_diff hξ
  unfold clock damp
  fun_prop

theorem warp_diff (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Icc 0 T) :
    ContDiffAt ℝ 1 (fun r => warp d T r s) ξ := by
  have hh := clock_diff hξ d
  have hu : ContDiffAt ℝ 1
      (fun r => cutoff d (fraction d T s * clock (beta d) (time r))) ξ := by
    unfold cutoff
    fun_prop
  have hv := hu.log (warp_gap hd hT hξ hs).ne'
  exact hv.neg.div_const _

theorem τ_diff (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hi : i ≤ g.size) : ContDiffAt ℝ 1 (fun r => warp d T r (g.time i)) ξ :=
  warp_diff hd hT hξ (g.mem hi)

#print axioms warp_diff
#print axioms τ_diff

end Arch
end
end Landau.Sharp
