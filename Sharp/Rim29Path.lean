module
public import Sharp.Rim29Sum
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
namespace Path

variable (m : Mesh d T) (k : Fin d) (w : m.Words)

def turns (i : ℕ) : Mat d :=
  if hi : i < m.grid.size then spin k (m.grid.dt i) (w ⟨i,hi⟩) else 1

theorem turns_eq (hi : i < m.grid.size) :
    turns m k w i = spin k (m.grid.dt i) (w ⟨i,hi⟩) := by rw [turns,dite_eq_left hi]

theorem turns_orth (hd : 2 ≤ d) (i : ℕ) : Orth (turns m k w i) := by
  unfold turns
  split
  · exact spin_orth hd _ _ _
  simp [Orth]

def O (i : Fin m.grid.size) := later (turns m k w) m.grid.size i

theorem orth (hd : 2 ≤ d) (i : Fin m.grid.size) :
    O m k w i * (O m k w i)ᵀ = 1 :=
  later_orth _ (turns_orth m k w hd) _ _

theorem orth' (hd : 2 ≤ d) (i : Fin m.grid.size) :
    (O m k w i)ᵀ * O m k w i = 1 :=
  mul_eq_one_comm.mp (orth m k w hd i)

theorem path_next (x : Space d) (hi : i < m.grid.size) :
    (m.path k x w (i+1)).1 = (m.path k x w i).1.step k (m.grid.dt i) (m.heat i) (w ⟨i,hi⟩) :=
  congrArg Prod.fst (Branch.succ (beginAt x) (m.update k x) w hi)

theorem mean_path (x : Space d) (hi : i ≤ m.grid.size) :
    (m.path k x w i).1.m = Real.exp (-m.grid.time i) • (orbit (turns m k w) i *ᵥ x) := by
  induction i with
  | zero =>
    rw [m.grid.first,neg_zero,Real.exp_zero,one_smul,orbit,Matrix.one_mulVec]
    rfl
  | succ i ih =>
    rw [path_next m k w x hi,step_mean,ih (Nat.le_of_succ_le hi),Matrix.mulVec_smul,
      smul_smul,← Real.exp_add,orbit,turns_eq _ _ _ hi,Matrix.mulVec_mulVec,
      show -m.grid.dt i + -m.grid.time i = -m.grid.time (i+1) by unfold Grid.dt; ring]

theorem cov_path (hd : 2 ≤ d) (x : Space d) (hi : i ≤ m.grid.size) :
    (m.path k x w i).1.Q = covariance m (turns m k w) i := by
  induction i with
  | zero =>
    change (0 : Mat d) = _
    simp [covariance]
  | succ i ih =>
    rw [path_next m k w x hi,step_cov,ih (Nat.le_of_succ_le hi),
      covariance_succ m _ (turns_orth m k w hd),turns_eq _ _ _ hi]

theorem mean (x : Space d) :
    (m.finalNode k x w).1.m = Real.exp (-T) • (orbit (turns m k w) m.grid.size *ᵥ x) := by
  rw [Mesh.finalNode,mean_path _ _ _ _ le_rfl,m.grid.last]

theorem cov (hd : 2 ≤ d) (x : Space d) :
    (m.finalNode k x w).1.Q =
      rotatedFamily (O m k w) (fun i => injection m T i) :=
  (cov_path m k w hd x le_rfl).trans (as_sum _ _)

end Path

#print axioms Path.mean
#print axioms Path.cov

end Rim
end
end Landau.Sharp
