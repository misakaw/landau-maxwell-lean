module
public import Sharp.TriEntropy28Blocks
public import Sharp.TriEntropy28Angles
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

theorem Data.residual_bound (h : Data p v t s l η) (hr : Ready (Rotation.root s) N) :
    (2*residual p v s l N)^2 ≤ 44/25*(s^2*l/2) :=
  h.cold_weight (right_mem_Ioc.mpr h.window.pos) hr
    (fun i => origin (Rotation.root s) (v i) (angle (Rotation.root s) N))
    (fun i => remainderVec (Rotation.root s) (v i) (angle (Rotation.root s) N))
    (h.residual_sum hr)

theorem Data.side_bound (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) :
    (2*side p v u l N)^2 ≤ 44/25*(8*(u*l)) :=
  h.cold_weight hu hr (fun i => origin (Rotation.root u) (v i) (angle (Rotation.root u) N))
    (fun i => shifted (Rotation.root u) (v i) (angle (Rotation.root u) N))
    (h.side_second_sum hu hr)

def straight (q l : ℝ) (v : Tag) (F : Rotation.Phase N) :=
  action (chance N) (commonCov q l N) (origin q v F) (liftHot (directValue q v F))

def spinning (q l : ℝ) (v : Tag) (F D : Rotation.Phase N) :=
  action (chance N) (commonCov q l N) (origin q v F) (hotOnly (angularStep q v F D))

theorem Data.straight_bound (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) (F : Rotation.Phase N) :
    (2*∑ i, p i * straight (Rotation.root u) l (v i) F)^2 ≤ 341/500*(89/1000*l) :=
  h.hot_weight hu hr (fun i => origin (Rotation.root u) (v i) F)
    (fun i => directValue (Rotation.root u) (v i) F) (h.direct_sum hr F)

theorem Data.spinning_bound (h : Data p v t s l η) (hu : u ∈ Ioc (0:ℝ) s)
    (hr : Ready (Rotation.root u) N) (F : Rotation.Phase N) :
    (2*∑ i, p i * spinning (Rotation.root u) l (v i) F
      (deltaAngle (Rotation.root u) s (Rotation.root s) u N))^2 ≤
      341/500*(l*discrepancy t s u) :=
  h.hot_weight hu hr (fun i => origin (Rotation.root u) (v i) F)
    (fun i j => angularStep (Rotation.root u) (v i) F
      (deltaAngle (Rotation.root u) s (Rotation.root s) u N) j 0) (h.joint_second hu hr F)

#print axioms Data.residual_bound
#print axioms Data.side_bound
#print axioms Data.straight_bound
#print axioms Data.spinning_bound

end TriEntropy
end
end Landau.Sharp
