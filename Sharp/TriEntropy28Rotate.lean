module
public import Sharp.TriEntropy28Restore
public import Sharp.TriEntropy28Direct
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

variable {U : ℝ → Rotation.Phase N} {D : Rotation.Phase N}

theorem point_turn (h : ∀ τ, HasDerivAt (fun r => U r τ) (D τ) z)
    (q : ℝ) (w : Tag) (i : Draw N) (j : Fin 3) :
    HasDerivAt (fun r => vect q w (U r) i j) (angularStep q w (U z) D i j) z :=
  Rotation.turn_deriv q N w.p w.r (plane N i) j (h (coin N i))

theorem angular_cont (h : ∀ τ, HasDerivAt (fun r => U r τ) (D τ) z)
    (q : ℝ) (w : Tag) (i : Draw N) (j : Fin 3) :
    ContinuousAt (fun r => angularStep q w (U r) D i j) z :=
  continuousAt_const.mul (point_turn h q w.perp i j).continuousAt

theorem fixed_rotation (hc : Proper (chance N) (commonCov q l N))
    (h : ∀ τ, HasDerivAt (fun r => U r τ) (D τ) z) (w : Tag) :
    FrameAt (chance N) 0 (fun _ => commonCov q l N) 0
      (fun r => origin q w (U r)) (fun r => angularStep q w (U r) D)
      (fun r => hotOnly (vect q w (U r))) (fun r => hotOnly (angularStep q w (U r) D)) z := by
  refine ⟨hc,zero_symmetric,fun i => ?_,fun i => ?_,fun i => ?_,
    fun _ _ _ => continuousAt_const,angular_cont h q w,fun i j => ?_⟩
  · rw [boostMat_zero]
    exact fun j k => hasDerivAt_const _ _
  · rw [boostVec_zero]
    exact fun j => position_deriv q w.a w.p w.r (plane N i) j (h (coin N i))
  · rw [boostVec_zero]
    intro j
    fin_cases j
    · exact point_turn h q w i 0
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  · fin_cases j
    · exact angular_cont h q w i 0
    · exact continuousAt_const
    · exact continuousAt_const

def jointFeedback (q l : ℝ) (w : Tag) (F D : Rotation.Phase N) :=
  feedback (chance N) (commonCov q l N) (origin q w F) (hotOnly (vect q w F))
    (angularStep q w F D) 0

theorem joint_one_deriv (hd : Differential) (hc : Proper (chance N) (commonCov q l N))
    (w : Tag) (s Q u z : ℝ) :
    HasDerivAt (fun r => hotAction q l w (jointAngle q s Q u N r))
      (spinning q l w (jointAngle q s Q u N z) (deltaAngle q s Q u N) +
       jointFeedback q l w (jointAngle q s Q u N z) (deltaAngle q s Q u N)) z :=
  @hd _ _ _ _ _ _ _ _ _ _ (Eventually.of_forall fun r => fixed_rotation
    (U:=jointAngle q s Q u N) hc (speed_joint q s Q u r N) w)

theorem Data.joint_deriv (hd : Differential) (h : Data p v t s l η)
    (hu : u ∈ Ioc (0:ℝ) s) (hn : 0 < N) (z : ℝ) :
    let q := Rotation.root u
    let F := jointAngle q s (Rotation.root s) u N z
    let D := deltaAngle q s (Rotation.root s) u N
    HasDerivAt (joint p v s l N u)
      ((∑ i, p i * spinning q l (v i) F D) +
       (∑ i, p i * jointFeedback q l (v i) F D)) z := by
  have hc := common_proper (h.interval hu) hn h.factor
  have hx := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (joint_one_deriv hd hc (v i) s (Rotation.root s) u z).const_mul (p i)
  simpa only [mul_add,Finset.sum_add_distrib] using! hx

#print axioms fixed_rotation
#print axioms Data.joint_deriv

end TriEntropy
end
end Landau.Sharp
