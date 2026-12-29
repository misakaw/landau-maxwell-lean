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

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Trace29 (rotatedDiag rotatedFamily)
open Rim (later)
variable {n N : ℕ}

def carry (P V : Mat d) := P*V*Pᵀ

theorem carry_mul (A B V : Mat d) : carry (A*B) V = carry A (carry B V) := by
  simp only [carry,Matrix.transpose_mul,Matrix.mul_assoc]

theorem carry_add (A B V : Mat d) : carry A (B+V) = carry A B + carry A V := by
  rw [carry,carry,carry,mul_add,add_mul]

theorem carry_scale (a : ℝ) (A V : Mat d) :
    carry (a • A) V = a^2 • carry A V := by
  simp only [carry,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

/-- Covariance by a forward recursion with no inverses or rank assumptions. -/
def accumulate (M J : ℕ → Mat d) : ℕ → Mat d
  | 0 => 0
  | m+1 => carry (M m) (accumulate M J m) + J m

/-- Physical sum of the independent heat deposits transported by later rotations. -/
def sumAt (P : ℕ → Mat d) (w : ℕ → Space d) (n : ℕ) :=
  ∑ i ∈ Finset.range n, rotatedDiag (later P n i) (w i)

theorem sumAt_succ {P : ℕ → Mat d} (hp : ∀ i, Orth (P i)) (w : ℕ → Space d) (n : ℕ) :
    sumAt P w (n+1) = carry (P n) (sumAt P w n) + Matrix.diagonal (w n) := by
  rw [sumAt,Finset.sum_range_succ,Rim.later_last P hp,carry,sumAt,Finset.mul_sum,
    Finset.sum_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · simp only [Rim.later_succ,rotatedDiag,Matrix.transpose_mul,Matrix.mul_assoc]
  simp [rotatedDiag]

theorem sumAt_fin (P : ℕ → Mat d) (w : ℕ → Space d) (n : ℕ) :
    sumAt P w n = rotatedFamily (fun i : Fin n => later P n i) (fun i => w i) := by
  rw [sumAt,rotatedFamily]
  exact (Fin.sum_univ_eq_sum_range (fun i => rotatedDiag (later P n i) (w i)) _).symm

variable {P D M J : ℕ → Mat d} {w : ℕ → Space d}

theorem orbit_transport (hs : ∀ i < N, P i * D i = D (i+1) * M i) :
    orbit P N * D 0 = D N * orbit M N := by
  induction N with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit,orbit,mul_assoc,ih (fun i hi => hs i (Nat.lt_succ_of_lt hi)),
      ← mul_assoc,hs n (Nat.lt_succ_self n),mul_assoc]

theorem sumAt_transport (hp : ∀ i, Orth (P i))
    (hs : ∀ i < N, P i * D i = D (i+1) * M i)
    (hj : ∀ i < N, carry (D (i+1)) (J i) = Matrix.diagonal (w i)) :
    sumAt P w N = carry (D N) (accumulate M J N) := by
  induction N with
  | zero => simp [sumAt,accumulate,carry]
  | succ n ih =>
    rw [sumAt_succ hp,ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
       (fun i hi => hj i (Nat.lt_succ_of_lt hi)),← carry_mul,
       hs n (Nat.lt_succ_self n),carry_mul,accumulate,carry_add,hj n (Nat.lt_succ_self n)]

#print axioms orbit_transport
#print axioms sumAt_transport

end Hinge
end
end Landau.Sharp
