module
public import Sharp.Rim29Rotation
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

theorem rotate_step (P A : Mat d) (z : Space d) (c : ℝ) :
    c • (P*rotatedDiag A z*Pᵀ) = rotatedDiag (P*A) (fun b => c*z b) := by
  have he : c • Matrix.diagonal z = Matrix.diagonal (fun b => c*z b) := by
    ext i j
    simp [Matrix.diagonal_apply]
  simp only [rotatedDiag,← he,Matrix.transpose_mul,Matrix.mul_assoc,mul_smul_comm,smul_mul_assoc]

variable (m : Mesh d T)

def injection (t : ℝ) (i : ℕ) (b : Fin d) :=
  Real.exp (-2*(t-m.grid.time (i+1))) * (m.grid.dt i*(2*m.heat i b))

theorem injection_last (i : ℕ) :
    m.grid.dt i • Matrix.diagonal (fun b => 2*m.heat i b) =
      Matrix.diagonal (injection m (m.grid.time (i+1)) i) := by
  ext j k
  simp [injection,Matrix.diagonal_apply]

theorem injection_shift (n i : ℕ) :
    injection m (m.grid.time (n+1)) i =
      fun b => Real.exp (-2*m.grid.dt n) * injection m (m.grid.time n) i b := by
  funext b
  unfold injection
  conv_rhs => rw [← mul_assoc,← Real.exp_add]
  congr 2
  unfold Grid.dt
  ring

variable (P : ℕ → Mat d)

/-- The covariance at time n is a sum of heat increments.
Only the rotations following a given increment act on it. -/
def covariance (n : ℕ) :=
  ∑ i ∈ Finset.range n,
    rotatedDiag (later P n i) (injection m (m.grid.time n) i)

theorem covariance_succ (hp : ∀ i, Orth (P i)) (n : ℕ) :
    covariance m P (n+1) =
      Real.exp (-2*m.grid.dt n) • (P n * covariance m P n * (P n)ᵀ) +
        Matrix.diagonal (fun b => m.grid.dt n*(2*m.heat n b)) := by
  rw [covariance,Finset.sum_range_succ,later_last P hp,covariance,Finset.mul_sum,
    Finset.sum_mul,Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [injection_shift,later_succ,rotate_step]
  simp [rotatedDiag,injection]

theorem as_sum :
    covariance m P m.grid.size =
      rotatedFamily (fun i : Fin m.grid.size => later P m.grid.size i)
        (fun i => injection m T i) := by
  rw [covariance,m.grid.last,rotatedFamily]
  exact (Fin.sum_univ_eq_sum_range (fun i =>
    rotatedDiag (later P m.grid.size i) (injection m T i)) _).symm

#print axioms covariance_succ
#print axioms as_sum

end Rim
end
end Landau.Sharp
