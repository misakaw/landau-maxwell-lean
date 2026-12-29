module
public import Sharp.Recursion29State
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
theorem swing_add (k : Fin d) (u v : Space d) (a b : ℝ) :
    swing k (u+v) a b = swing k u a b + swing k v a b := by
  rw [swing,swing,swing,Matrix.vecMulVec_add,Matrix.add_vecMulVec,smul_add,smul_add]
  abel

theorem swing_smul (k : Fin d) (t : ℝ) (u : Space d) (a b : ℝ) :
    swing k (t • u) a b = t • swing k u a b := by
  rw [swing,swing,Matrix.vecMulVec_smul,Matrix.smul_vecMulVec,smul_sub,
    smul_comm a t,smul_comm b t]

theorem first_dir_add (k : Fin d) (a : ℝ) (w v : Coefs) (z u y : Space d) (X : State d) :
    first k a w v z (u+y) X = first k a w v z u X + first k a w v z y X := by
  simp only [first,pack_add,P,Pdot,swing_add,Matrix.add_mulVec,kick,smul_add,pair,
    Matrix.transpose_add,add_mul,mul_add,add_dotProduct]
  congr 1 <;> abel

theorem first_dir_smul (k : Fin d) (a : ℝ) (w v : Coefs) (z u : Space d)
    (t : ℝ) (X : State d) :
    first k a w v z (t • u) X = t • first k a w v z u X := by
  simp only [first,pack_smul,P,Pdot,swing_smul,Matrix.smul_mulVec,kick,pair,
    Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_dotProduct,
    smul_eq_mul,mul_zero,mul_assoc,smul_add]
  congr 1 <;> module

theorem noise_linear (k : Fin d) (a : ℝ) (w v : Coefs) (z : Space d)
    (X : State d) (i : Index d) :
    Linear (fun u => first k a w v z u X i) :=
  ⟨fun u y => congrFun (first_dir_add k a w v z u y X) i,
   fun t u => congrFun (first_dir_smul k a w v z u t X) i⟩

#print axioms noise_linear

end Recursion
end
end Landau.Sharp
