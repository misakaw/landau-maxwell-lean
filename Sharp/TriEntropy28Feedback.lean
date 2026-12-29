module
public import Sharp.TriEntropy28Inputs
public import Sharp.TriEntropy28Spin
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

def axialFeedback (q l : ℝ) (w : Tag) (F D : Rotation.Phase N) :=
  feedback (chance N) (commonCov q l N) (origin q w F) (hotOnly (vect q w F))
    (fast q w F D) (commonSlope q l N)

theorem Data.axial_feedback (hm : Moments) (h : Data p v t s l η)
    (hu : u ∈ Ioc (0:ℝ) s) (hr : Ready (Rotation.root u) N) (F : Rotation.Phase N) :
    (∑ i, p i * axialFeedback (Rotation.root u) l (v i) F
      (shiftRate s (Rotation.root s) N))^2 ≤
      69/50*l*(Pivot.halfMean t s l u + Pivot.halfMatrix l u) := by
  have hc := common_proper (h.interval hu) hr.pos h.factor
  have hs := common_symmetric (Rotation.root u) l N
  rw [mul_comm (69/50*l)]
  refine h.linear_square (fun i => hc.cost_nonneg
    (fast (Rotation.root u) (v i) F (shiftRate s (Rotation.root s) N)) hs)
    (by norm_num) (fun i => ?_) (h.axis_cost hu hr F)
  exact hm.axial hc hs (v i).L_nonneg (h.hot_control hu hr)
    _ _ _ (hr.vect_second (v i) F) (hr.vect_fourth (v i) F)

theorem Data.axial_bias (hm : Moments) (h : Data p v t s l η)
    (hu : u ∈ Ioc (0:ℝ) s) (hr : Ready (Rotation.root u) N) (F : Rotation.Phase N) :
    (∑ i, p i * axialBias (Rotation.root u) l (v i) F)^2 ≤
      (3*69/100*l)*(17/10*l) := by
  have hc := common_proper (h.interval hu) hr.pos h.factor
  rw [mul_comm (3*69/100*l),show (3:ℝ)*69/100 = 207/100 by norm_num]
  refine h.linear_square (fun i => hc.cost_nonneg
    (vect (Rotation.root u) (v i).perp F) zero_symmetric)
    (by norm_num) (fun i => ?_) (h.angle_cost hu hr F)
  have h2 := hr.vect_second (v i).perp F
  have h4 := hr.vect_fourth (v i).perp F
  rw [Tag.L_perp] at h2 h4
  exact hm.hot hc (v i).L_nonneg (h.hot_control hu hr) _ _ _ h2 h4

theorem Data.turn_bias (hm : Moments) (h : Data p v t s l η)
    (hr : Ready (Rotation.root s) N) (z : ℝ) :
    (∑ i, p i * turnBias (Rotation.root s) l N (v i) z)^2 ≤
      (2*l*(44/25))*(17/10*l) := by
  have hc := common_proper h.left hr.pos h.factor
  have hu : s ∈ Ioc (0:ℝ) s := right_mem_Ioc.mpr h.window.pos
  have ht := common_trace hr h.window.low (h.bound_width hu)
  rw [show (2*l*(44/25))*(17/10*l) = (17/10*l)*(88/25*l) by ring]
  refine h.linear_square (fun i => hc.cost_nonneg
    (vect (Rotation.root s) (v i).perp (angle (Rotation.root s) N)) zero_symmetric)
    (by norm_num) (fun i => ?_) (h.angle_cost hu hr (angle (Rotation.root s) N))
  exact hm.cold hc (v i).L_nonneg ht _ _ _ (sweep_hot _ _ _)
    (sweep_size hr.clock (v i) (rolling (Rotation.root s) N z))

#print axioms Data.axial_feedback
#print axioms Data.axial_bias
#print axioms Data.turn_bias

end TriEntropy
end
end Landau.Sharp
