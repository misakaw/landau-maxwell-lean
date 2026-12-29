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
theorem mean_add (X Y : State d) : mean (X+Y) = mean X + mean Y := rfl
theorem mean_smul (t : ℝ) (X : State d) : mean (t • X) = t • mean X := rfl
theorem velocity_add (X Y : State d) : velocity (X+Y) = velocity X + velocity Y := rfl
theorem velocity_smul (t : ℝ) (X : State d) : velocity (t • X) = t • velocity X := rfl
theorem cov_add (X Y : State d) : cov (X+Y) = cov X + cov Y := rfl
theorem cov_smul (t : ℝ) (X : State d) : cov (t • X) = t • cov X := rfl
theorem rate_add (X Y : State d) : rate (X+Y) = rate X + rate Y := rfl
theorem rate_smul (t : ℝ) (X : State d) : rate (t • X) = t • rate X := rfl

theorem first_add (k : Fin d) (a : ℝ) (w v : Coefs) (z u : Space d) (X Y : State d) :
    first k a w v z u (X+Y) = first k a w v z u X + first k a w v z u Y := by
  simp only [first,pack_add,mean_add,velocity_add,cov_add,rate_add,Pi.add_apply,
    Matrix.mulVec_add,add_smul,pair,mul_add,add_mul]
  congr 1 <;> abel

theorem first_smul (k : Fin d) (a : ℝ) (w v : Coefs) (z u : Space d)
    (t : ℝ) (X : State d) :
    first k a w v z u (t • X) = t • first k a w v z u X := by
  simp only [first,pack_smul,mean_smul,velocity_smul,cov_smul,rate_smul,Pi.smul_apply,
    smul_eq_mul,Matrix.mulVec_smul,smul_add,pair,Matrix.smul_mul,Matrix.mul_smul,
    mul_zero,mul_smul,mul_left_comm t]

theorem second_add (k : Fin d) (a : ℝ) (w v : Coefs) (θ : ℝ)
    (u : Space d) (X Y : State d) :
    second k a w v θ u (X+Y) = second k a w v θ u X + second k a w v θ u Y := by
  simp only [second,pack_add,mean_add,velocity_add,cov_add,rate_add,Pi.add_apply,
    Matrix.mulVec_add,add_smul,pair,pushed,carry,mul_add,add_mul]
  congr 1 <;> abel

theorem second_smul (k : Fin d) (a : ℝ) (w v : Coefs) (θ : ℝ)
    (u : Space d) (t : ℝ) (X : State d) :
    second k a w v θ u (t • X) = t • second k a w v θ u X := by
  simp only [second,pack_smul,mean_smul,velocity_smul,cov_smul,rate_smul,Pi.smul_apply,
    smul_eq_mul,Matrix.mulVec_smul,smul_add,pair,pushed,carry,
    Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_zero,mul_smul]

theorem first_linear (k : Fin d) (a : ℝ) (w v : Coefs) (z u : Space d) (i : Index d) :
    Linear (fun X => first k a w v z u X i) :=
  ⟨fun X Y => congrFun (first_add k a w v z u X Y) i,
   fun t X => congrFun (first_smul k a w v z u t X) i⟩

theorem second_linear (k : Fin d) (a : ℝ) (w v : Coefs) (θ : ℝ)
    (u : Space d) (i : Index d) :
    Linear (fun X => second k a w v θ u X i) :=
  ⟨fun X Y => congrFun (second_add k a w v θ u X Y) i,
   fun t X => congrFun (second_smul k a w v θ u t X) i⟩

#print axioms first_linear
#print axioms second_linear

end Recursion
end
end Landau.Sharp
