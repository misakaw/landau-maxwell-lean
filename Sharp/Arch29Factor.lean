module
public import Sharp.Arch29Label
public import Sharp.Arch29Regular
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
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
variable (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
  (hξ : ξ ∈ Ioo (0:ℝ) 1)

theorem amount_diff (T δ ξ : ℝ) : ContDiffAt ℝ 1 (amount T δ) ξ := by
  unfold amount
  fun_prop

include hξ in
theorem cap_diff (hd' : 2 ≤ d) (T δ : ℝ) :
    ContDiffAt ℝ 1 (fun r => cap d (amount T δ r) (time r)) ξ := by
  have ht := time_diff hξ
  have ha := amount_diff T δ ξ
  simp only [cap,Vista.physical_width hd',scale,damp]
  fun_prop

include hd hT hδ hξ

theorem factor_diff :
    ContDiffAt ℝ 1 (fun r => normFactor d (amount T δ r) (time r)) ξ := by
  have ht := time_diff hξ
  have hc := clock_diff hξ d
  have he : ContDiffAt ℝ 1 (fun r => damp (1+beta d) (time r)) ξ := by
    unfold damp
    fun_prop
  have hp := clock_pos hd (time_pos hξ)
  have hu := Vista.damp_pos (1+beta d) (time ξ)
  have hv := cap_pos hd (time_pos hξ) (amount_mem hT hδ hξ)
  exact ((cap_diff hξ (d:=d) (by omega) T δ).div (hc.mul he) (mul_pos hp hu).ne').sqrt
    (div_pos hv (mul_pos hp hu)).ne'

theorem unit_diff (k b : Fin d) :
    ContDiffAt ℝ 1 (fun r => units k (amount T δ r) (time r) b) ξ := by
  by_cases hb : b = k
  · simp only [units,ite_eq_left hb,chartUnit,scale]
    have hf := factor_diff hd hT hδ hξ
    have hc := clock_diff hξ d
    have ht := time_diff hξ
    fun_prop
  simp only [units,ite_eq_right hb]
  exact (cap_diff hξ (d:=d) (by omega) T δ).sqrt
    (cap_pos hd (time_pos hξ) (amount_mem hT hδ hξ)).ne'

theorem scaleAt_diff (k b : Fin d) :
    ContDiffAt ℝ 1 (fun r => scaleAt k T δ r b) ξ :=
  (unit_diff hd hT hδ hξ k b).inv
    (units_pos hd (time_pos hξ) (amount_mem hT hδ hξ) k b).ne'

theorem start_diff (k : Fin d) (x : Space d) (b : Fin d) :
    ContDiffAt ℝ 1 (fun r => start T δ k x r b) ξ := by
  have hf := factor_diff hd hT hδ hξ
  have hc := (clock_diff hξ d).sqrt (clock_pos hd (time_pos hξ)).ne'
  unfold start unitStart
  split <;> fun_prop

omit hT hδ in
theorem subtract_diff (T δ : ℝ) (k : Fin d) (x : Space d) (b : Fin d) :
    ContDiffAt ℝ 1 (fun r => subtract T δ k x r b) ξ := by
  by_cases hb : b = k
  · simp only [subtract,ite_eq_left hb]
    exact contDiffAt_const.div (clock_diff hξ d) (clock_pos hd (time_pos hξ)).ne'
  simp only [subtract,ite_eq_right hb]
  exact contDiffAt_const

#print axioms scaleAt_diff
#print axioms start_diff

end Arch
end
end Landau.Sharp
