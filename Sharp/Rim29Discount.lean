module
public import Sharp.Rim29Cap
public import Sharp.Vista29Strip
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}
open Sway (Track)
open scoped MatrixOrder
variable {O : Fin g.size → Mat d}
open Vista (Strip travelTime mass rateCap spent price)
variable {m : Mesh d T} {v : ℝ} {ι : Type*} [Fintype ι] {J : Cloud ι d}
theorem delta_small (h : Strip d T δ v) :
    δ ≤ scale T/6 := by
  have ht := (scale_range h.time).1
  have hu : (1+beta d)*v ≤ 1/6 := by
    linarith only [mul_le_mul_of_nonneg_right (Rectangle.small h.dim).2 h.pos.le,
      ht,h.hi]
  rw [h.value]
  linarith only [mul_le_mul_of_nonneg_right hu ht.le]

theorem drift_discount (hd : 4 ≤ d) (ht : 0 < T) (g : Grid T) :
    ∑ i, drift d g i ≤ scale T*(1-scale T) := by
  have hd' : 2 ≤ d := by omega
  have hj := Rectangle.small hd
  have hp := hj.1
  have hs := (scale_range ht).1
  have hu := Rectangle.remaining T
  rw [drift_total hd']
  refine le_trans (b := (1-scale T)*scale T*(1-beta d*scale T)) ?_ ?_
  · rw [Rectangle.drift hd',div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (Rectangle.quadratic ht (Ioc_subset_Icc_self hj)) hu.le]
  exact (mul_le_of_le_one_right (mul_nonneg hu.le hs.le)
    (sub_le_self _ (mul_nonneg hp.le hs.le))).trans_eq (mul_comm _ _)

#print axioms delta_small
#print axioms drift_discount

end Rim
end
end Landau.Sharp
