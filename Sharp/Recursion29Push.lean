module
public import Sharp.Recursion29Split
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Recursion
variable {d : ℕ}

open Loom (Row Table Slots atWord applyTo)
open scoped BigOperators
variable {ι α β : Type*} {f g : Row ι → ℝ}
open Matrix (vecMulVec)
open Flex (Mat)
open Hinge (Coefs diag block motion tangent deposit carry pushed)
open scoped Matrix
variable {O A B : Mat d} {k i j : Fin d} {x u : Space d}
    {F : Space d → ℝ} {w v : Coefs} {a θ : ℝ}
def pair (A C : Mat d) := A*C + C*Aᵀ

theorem carry_split (θ : ℝ) (A C : Mat d) :
    carry (1+θ • A) C = C + θ • pair A C + θ^2 • carry A C := by
  simp only [carry,pair,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,
    add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem pushed_split (θ : ℝ) (A D C B : Mat d) :
    pushed (1+θ • A) (θ • D) C B =
      B + θ • (pair D C + pair A B) + θ^2 • pushed A D C B := by
  simp only [pushed,pair,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,
    add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem pair_split (θ : ℝ) (A B C : Mat d) :
    pair (A+θ • B) C = pair A C + θ • pair B C := by
  simp only [pair,Matrix.transpose_add,Matrix.transpose_smul,
    add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul]
  module

theorem move_cov (k : Fin d) (w : Coefs) (u : Space d) (θ : ℝ) (C : Mat d) :
    carry (motion k u w θ) C + deposit k w θ =
      C + θ • pair (P k w u) C +
        θ^2 • (pair (Q k w u) C + carry (delta k w u θ) C + source k w) := by
  rw [motion_split,carry_split,delta,pair_split,deposit_split]
  module

theorem move_dotCov (k : Fin d) (w v : Coefs) (u : Space d) (θ : ℝ) (C B : Mat d) :
    pushed (motion k u w θ) (tangent k u w v θ) C B + deposit k v θ =
      B + θ • (pair (Pdot k w v u) C + pair (P k w u) B) +
        θ^2 • (pair (Qdot k w v u) C + pair (Q k w u) B +
          pushed (delta k w u θ) (deltaDot k w v u θ) C B + source k v) := by
  rw [motion_split,tangent_split,pushed_split,delta,deltaDot,pair_split,pair_split,deposit_split]
  module

#print axioms move_cov
#print axioms move_dotCov

end Recursion
end
end Landau.Sharp
