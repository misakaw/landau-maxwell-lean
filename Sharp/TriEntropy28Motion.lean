module
public import Sharp.TriEntropy28Profile
public import Sharp.TriEntropy28Masks
public import Sharp.TriEntropy28Mixed
public import Sharp.TriMoment28MotionPath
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

/-- A hot test with both mean and test rotated through the given angle.
The common covariance does not use that angle. -/
def hotAction (q l : ℝ) (v : Tag) (F : Rotation.Phase N) :=
  action (chance N) (commonCov q l N) (origin q v F) (hotOnly (vect q v F))

def axial (p : ι → ℝ) (v : ι → Tag) (s l : ℝ) (N : ℕ) (u : ℝ) :=
  ∑ i, p i * hotAction (Rotation.root u) l (v i) (advancing s (Rotation.root s) N u)

def joint (p : ι → ℝ) (v : ι → Tag) (s l : ℝ) (N : ℕ) (u z : ℝ) :=
  ∑ i, p i * hotAction (Rotation.root u) l (v i)
    (jointAngle (Rotation.root u) s (Rotation.root s) u N z)

/-- In this derivative only the test vector varies. -/
def sweepAction (q l : ℝ) (N : ℕ) (v : Tag) (z : ℝ) :=
  action (chance N) (commonCov q l N) (origin q v (angle q N)) (sweep q v (rolling q N z))

def turn (p : ι → ℝ) (v : ι → Tag) (s l : ℝ) (N : ℕ) (z : ℝ) :=
  ∑ i, p i * sweepAction (Rotation.root s) l N (v i) z

def restAction (q l : ℝ) (N : ℕ) (v : Tag) :=
  action (chance N) (commonCov q l N) (origin q v (angle q N))
    (coldOnly (remainderVec q v (angle q N)))

def residual (p : ι → ℝ) (v : ι → Tag) (s l : ℝ) (N : ℕ) :=
  ∑ i, p i * restAction (Rotation.root s) l N (v i)

def sideAction (q l : ℝ) (N : ℕ) (v : Tag) :=
  action (chance N) (commonCov q l N) (origin q v (angle q N))
    (coldOnly (shifted q v (angle q N)))

def side (p : ι → ℝ) (v : ι → Tag) (u l : ℝ) (N : ℕ) :=
  ∑ i, p i * sideAction (Rotation.root u) l N (v i)

/-- The varying part of the full covariance carries the suffix angles. -/
def restoreAction (q δ η : ℝ) (N : ℕ) (v : Tag) (z : ℝ) :=
  action (chance N) (mixedCov q δ η N z) (origin q v (angle q N))
    (shifted q v (angle q N))

def restore (p : ι → ℝ) (v : ι → Tag) (s l η : ℝ) (N : ℕ) (z : ℝ) :=
  ∑ i, p i * restoreAction (Rotation.root s) (s*l) η N (v i) z

theorem common_proper (hu : u ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (hl : l ∈ Icc (0:ℝ) (1/4)) :
    Proper (chance N) (commonCov (Rotation.root u) l N) :=
  ⟨chance_nonneg N,chance_sum N,common_spd hu hn hl⟩

theorem restore_eq (ha : Admissible q δ η) (hn : 0 < N) (hz : z ∈ Icc (0:ℝ) 1) (v : Tag) :
    restoreAction q δ η N v z = action (chance N) (mixedCov q δ η N z)
       (origin q v (angle q N)) (vect q v (angle q N)) :=
  (ha.mixed_proper hn hz).action_shift _ _ (q^3 • label v.p v.r)

theorem Data.finish (h : Data p v t s l η) (hn : 0 < N) :
    restore p v s l η N 1 = profile p v s l η N :=
  Finset.sum_congr rfl fun i _ =>
    congrArg (p i * ·) (restore_eq h.proper hn (right_mem_Icc.mpr zero_le_one) (v i))

theorem joint_last_eq (p : ι → ℝ) (v : ι → Tag) (s l : ℝ) (N : ℕ) (u : ℝ) :
    joint p v s l N u 1 = axial p v s l N u := by
  rw [joint,joint_last,axial]

#print axioms Data.finish
#print axioms common_proper

end TriEntropy
end
end Landau.Sharp
