module
public import Sharp.Rim29Actual
public import Sharp.Rim29Discount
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
open Vista (Strip travelTime loadAt mass rateCap spent price bill)
variable {m : Mesh d T} {v : ℝ} {ι : Type*} [Fintype ι] {J : Cloud ι d}

theorem trace_budget (hd : 4 ≤ d) {y D : ℝ} (hy : 0 < y) (hD : 0 ≤ D)
    (hL : D ≤ y*(1-y)) (hδ : δ ≤ y/6) :
    (d:ℝ) - (d:ℝ)*y/(y+beta d*D) ≤ (1-δ)^2 := by
  have hd' : 2 ≤ d := by omega
  have hj := Rectangle.small hd
  have hj₀ := hj.1
  have hq : y+beta d*D ≤ 2*y := by
    linarith only [mul_le_mul_of_nonneg_right hj.2 hD,hL,sq_nonneg y,hy]
  have hp : 0 < y+beta d*D := by positivity
  refine le_trans (b := 1-y/2) ?_ (by linarith only [sq_nonneg δ,hδ,hy])
  rw [sub_le_comm,le_div_iff₀ hp]
  have he : (d:ℝ)*beta d*D = (1+beta d)*D :=
    congrArg (· * D) (by linarith only [beta_id hd'])
  linarith only [he,hL,mul_le_mul_of_nonneg_left hq hy.le]

theorem grid_budget (hu : Strip d T δ v) (g : Grid T) :
    (d:ℝ) - (d:ℝ)*scale T/(scale T+beta d*∑ i, drift d g i) ≤ (1-δ)^2 := by
  have hd : 2 ≤ d := by have := hu.dim; omega
  exact trace_budget hu.dim (Rectangle.positive hu.time)
    (Finset.sum_nonneg fun i _ => (drift_bounds hd g i).1)
    (drift_discount hu.dim hu.time g) (delta_small hu)

#print axioms trace_budget
#print axioms grid_budget

end Rim
end
end Landau.Sharp
