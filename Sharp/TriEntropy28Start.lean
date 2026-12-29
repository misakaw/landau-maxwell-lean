module
public import Sharp.TriEntropy28Inputs
public import Sharp.TriEntropy28Rotate
public import Sharp.TriEntropy28Warm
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

theorem Data.joint_feedback (hm : Moments) (h : Data p v t s l η)
    (hu : u ∈ Ioc (0:ℝ) s) (hr : Ready (Rotation.root u) N) (F : Rotation.Phase N) :
    (∑ i, p i * jointFeedback (Rotation.root u) l (v i) F
      (deltaAngle (Rotation.root u) s (Rotation.root s) u N))^2 ≤
      17/10*(l*discrepancy t s u)*(69/50*l) := by
  have hc := common_proper (h.interval hu) hr.pos h.factor
  refine h.linear_square (fun i => hc.cost_nonneg
    (angularStep (Rotation.root u) (v i) F
      (deltaAngle (Rotation.root u) s (Rotation.root s) u N)) zero_symmetric)
    (by norm_num) (fun i => ?_) (h.joint_turn_cost hu hr F)
  exact hm.axial hc zero_symmetric (v i).L_nonneg (h.hot_control hu hr)
    _ _ _ (hr.vect_second (v i) F) (hr.vect_fourth (v i) F)

theorem Data.start_control (hd : Differential) (hm : Moments) (h : Data p v t s l η) :
    HasStart p v t s l := by
  intro u hu N hr
  refine ⟨h.side_bound hu hr,fun z _ => ?_⟩
  let F := jointAngle (Rotation.root u) s (Rotation.root s) u N z
  exact ⟨_,_,h.joint_deriv hd hu hr.pos z,h.spinning_bound hu hr F,h.joint_feedback hm hu hr F⟩

theorem Data.axial_initial (hc : TimeLaw) (hd : Differential) (hm : Moments)
    (h : Data p v t s l η) (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioc 0 s ∧
      ∀ᶠ N in atTop, axial p v s l N a ≤ ε :=
  h.small_start hc (h.start_control hd hm) he

#print axioms Data.start_control
#print axioms Data.axial_initial

end TriEntropy
end
end Landau.Sharp
