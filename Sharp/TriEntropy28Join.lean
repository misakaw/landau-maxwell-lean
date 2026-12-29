module
public import Sharp.TriEntropy28Motion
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

theorem sweep_hot (q : ℝ) (v : Tag) (F : Rotation.Phase N) (i : Draw N) :
    sweep q v F i 0 = 0 := by
  rw [sweep,Pi.smul_apply,cold_hot,smul_eq_mul]
  exact mul_zero _

theorem sweep_first (q : ℝ) (v : Tag) (N : ℕ) :
    sweep q v (rolling q N 0) = fun _ => q^3 • label v.p v.r := by
  funext i
  rw [sweep,rolling,zero_mul,Rotation.cold_zero,Matrix.one_mulVec]

theorem sweep_split (h : Proper (chance N) (commonCov q l N)) (v : Tag) :
    action (chance N) (commonCov q l N) (origin q v (angle q N)) (vect q v (angle q N)) =
      hotAction q l v (angle q N) + restAction q l N v + sweepAction q l N v 1 := by
  rw [sweepAction,rolling_last]
  exact h.action_side _ _ _ (sweep_hot _ _ _)

theorem side_split (h : Proper (chance N) (commonCov q l N)) (v : Tag) :
    action (chance N) (commonCov q l N) (origin q v (angle q N)) (vect q v (angle q N)) =
      hotAction q l v (angle q N) + sideAction q l N v :=
  h.action_center _ _ (q^3 • label v.p v.r) (mul_zero _)

theorem Data.turn_zero (h : Data p v t s l η) (hn : 0 < N) : turn p v s l N 0 = 0 := by
  have hc := common_proper h.left hn h.factor
  simp only [turn,sweepAction,sweep_first,hc.action_const,mul_zero,Finset.sum_const_zero]

theorem Data.join (h : Data p v t s l η) (hn : 0 < N) :
    restore p v s l η N 0 = axial p v s l N s + residual p v s l N + turn p v s l N 1 := by
  have hz := mixed_zero h.proper.clock l η N
  rw [width_id h.left] at hz
  simp only [restore,axial,residual,turn,advancing_last h.window.pos,
    restore_eq h.proper hn (left_mem_Icc.mpr zero_le_one),hz,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sweep_split (common_proper h.left hn h.factor),mul_add,mul_add]

theorem Data.joint_start (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s) (hn : 0 < N) :
    profile p v u l 0 N = joint p v s l N u 0 + side p v u l N := by
  have hz := mixed_flat (h.moving hu).clock l 1 N
  rw [width_id (h.interval hu)] at hz
  simp only [profile,treeAction,joint,joint_first,side,hz,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [side_split (common_proper (h.interval hu) hn h.factor),mul_add]

#print axioms Data.turn_zero
#print axioms Data.join
#print axioms Data.joint_start

end TriEntropy
end
end Landau.Sharp
