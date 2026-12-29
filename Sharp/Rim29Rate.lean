module
public import Sharp.Rim29Budget
public import Sharp.Rim29Estimate
public import Sharp.Trace29FisherTwoScale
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
variable [NeZero d]

theorem trace_le (hs : Standard μ) (hu : Strip d T (diffusivity μ k) v)
    (hO : ∀ i, Orth (O i)) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hp : (C k g (diffusivity μ k) (actual μ k) O θ).PosDef) :
    within g k (diffusivity μ k) (actual μ k) θ O := by
  have hd : 2 ≤ d := by have := hu.dim; omega
  have hj := Rectangle.small hu.dim
  have hδ := hu.range
  have hl : diffusivity μ k < 1 := by linarith only [hδ.2,hu.short]
  have hh : diffusivity μ k ≤ 1/6 := by linarith only [hδ.2,hu.short]
  have hy := Rectangle.positive hu.time
  obtain ⟨hc,hm,hb⟩ := actual_constraints hs hu.dim hδ.1.le
  have hstep (i : Fin g.size) (b : Fin d) := Trace29.physical_step_hpm k b
    (weight g i) (drift d g i) (diffusivity μ k) (beta d) θ (actual μ k)
    (drift_bounds hd g i).2 (drift_bounds hd g i).1 hδ.1.le hh
    hj.1.le (by linarith only [hj.2]) hθ.1 hθ.2 hc.axis hc.lower hc.bounded
  have hlw : ∑ i, drift d g i ≤ scale T :=
    (Finset.sum_le_sum fun i _ => (drift_bounds hd g i).2).trans_eq (weight_total g)
  unfold C at hp
  have hq := unscale (sq_pos_of_pos hy) hp
  have ha := Trace29.physical_rotated_mixture_fisher_bound_two_scale O k
    (weight g) (drift d g) (diffusivity μ k) (beta d) θ
    (diffusivity μ k/(1-diffusivity μ k)) (actual μ k) (scale T)
    hd (beta_id hd) hj.1.le hδ.1.le hl.le hl (div_mul_cancel₀ _ (sub_pos.mpr hl).ne')
    hθ.1 hθ.2 hy hc.axis hm
    (square_mass hd hc.lower hb hm) (weight_total g)
    (fun i => (drift_bounds hd g i).1) hlw hb (fun i => (hO i).reverse) hO
    (fun i b => (hstep i b).1) (fun i b => (hstep i b).2) hq (grid_budget hu g)
  unfold within
  rw [Trace29.rotatedPerturbation_eq_sum]
  exact ha

theorem rate (hs : Standard μ) (hu : Strip d T (diffusivity μ k) v)
    (m : Mesh d T) (x : Space d) (hθ : θ ∈ Icc (0:ℝ) 1) :
    (track m k x (diffusivity μ k) (actual μ k)).rate θ ≤ spent (diffusivity μ k) := by
  have hd : 2 ≤ d := by have := hu.dim; omega
  have hc := (actual_constraints hs hu.dim hu.range.1.le).1
  have hp := (around hd hu.time ⟨hu.range.1.le,hu.range.2.trans hu.short⟩ hc.bounded
    hc.axis hθ m x).self_of_nhds.proper
  exact rate_le hu.time hp fun j => trace_le hs hu (axes_orth hd m k j) hθ (hp.spd j)

#print axioms trace_le
#print axioms rate

end Rim
end
end Landau.Sharp
