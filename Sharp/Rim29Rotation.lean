module
public import Sharp.Flux29End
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

/-- The convention is left multiplication by the latest rotation. -/
def spin (k : Fin d) (h : ℝ) (u : Draw d) :=
  turn (hot k u.2) (hotAngle h) * turn (cold k u.1.1 u.1.2) (coldAngle d h)

def Orth (A : Mat d) := A*Aᵀ=1

theorem Orth.reverse (ha : Orth A) : Aᵀ*A = 1 := mul_eq_one_comm.mp ha
theorem Orth.rev (ha : Orth A) : Orth Aᵀ := by
  rw [Orth,Matrix.transpose_transpose]
  exact ha.reverse

theorem Orth.mul (ha : Orth A) (hb : Orth B) : Orth (A*B) := by
  unfold Orth at hb
  rw [Orth,Matrix.transpose_mul,mul_assoc,← mul_assoc B,hb,one_mul]
  exact ha

theorem spin_orth (hd : 2 ≤ d) (k : Fin d) (h : ℝ) (u : Draw d) :
    Orth (spin k h u) :=
  Orth.mul ((hot_simple hd k u.2).orthogonal' _) ((cold_simple k u.1.1 u.1.2).orthogonal' _)

theorem step_mean (k : Fin d) (h : ℝ) (z : Space d) (u : Draw d) (X : State d) :
    (X.step k h z u).m = Real.exp (-h) • (spin k h u *ᵥ X.m) := by
  simp only [State.step,State.inject,State.drift,State.second,State.first,State.spin,
    State.move,spin,Matrix.mulVec_mulVec]

theorem step_cov (k : Fin d) (h : ℝ) (z : Space d) (u : Draw d) (X : State d) :
    (X.step k h z u).Q = Real.exp (-2*h) • (spin k h u * X.Q * (spin k h u)ᵀ) +
      Matrix.diagonal (fun b => h*(2*z b)) := by
  have he : h • Matrix.diagonal (fun b => 2*z b) =
      Matrix.diagonal (fun b => h*(2*z b)) := by
    ext i j
    simp [Matrix.diagonal_apply]
  simp only [State.step,State.inject,State.drift,State.second,State.first,State.spin,
    State.move,spin,Matrix.transpose_mul,Matrix.mul_assoc,he]

variable (P : ℕ → Mat d)

def orbit : ℕ → Mat d
  | 0 => 1
  | m+1 => P m * orbit m

theorem orbit_orth (hP : ∀ i, Orth (P i)) (m : ℕ) : Orth (orbit P m) := by
  induction m with
  | zero => simp [orbit,Orth]
  | succ i ih => exact (hP i).mul ih

def later (m i : ℕ) := orbit P m * (orbit P (i+1))ᵀ

theorem later_orth (hP : ∀ i, Orth (P i)) (m i : ℕ) : Orth (later P m i) :=
  (orbit_orth P hP m).mul (orbit_orth P hP (i+1)).rev

theorem later_last (hP : ∀ i, Orth (P i)) (m : ℕ) : later P (m+1) m = 1 :=
  orbit_orth P hP (m+1)

theorem later_succ (m i : ℕ) : later P (m+1) i = P m * later P m i :=
  mul_assoc _ _ _

#print axioms step_cov
#print axioms later_orth

end Rim
end
end Landau.Sharp
