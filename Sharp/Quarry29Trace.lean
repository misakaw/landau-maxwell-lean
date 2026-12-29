module
public import Sharp.Sill29State
public import Mathlib.LinearAlgebra.Matrix.Trace
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quarry

open Sill (State)
open Matrix (vecMulVec trace)
open scoped Matrix BigOperators
variable {q : ℕ}
abbrev Vec (q : ℕ) := Fin q → ℝ
abbrev Mat (q : ℕ) := Matrix (Fin q) (Fin q) ℝ

theorem rank_trace (w v : Vec q) (M : Mat q) :
    trace ((vecMulVec w v + M)*(vecMulVec w v + M)) =
      (v ⬝ᵥ w)^2+2*(v ⬝ᵥ M *ᵥ w)+trace (M*M) := by
  rw [add_mul,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_mul_comm (vecMulVec w v) M,Matrix.vecMulVec_mul_vecMulVec,
    Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,Matrix.trace_vecMulVec,
    dotProduct_smul,smul_eq_mul,dotProduct_comm (M *ᵥ w) v,dotProduct_comm w v]
  ring

theorem symm_dot (A : Mat q) (ha : Aᵀ = A) (v w : Vec q) :
    A *ᵥ v ⬝ᵥ w = v ⬝ᵥ A *ᵥ w := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,ha]

theorem border (k g : ℝ) (w v : Vec q) (A T : Mat q) (ht : Tᵀ = T) :
    (g • v + A *ᵥ w) ⬝ᵥ (k • w + T *ᵥ v) =
      k*g*(v ⬝ᵥ w)+g*(v ⬝ᵥ T *ᵥ v)+k*(w ⬝ᵥ A *ᵥ w)+v ⬝ᵥ (T*A) *ᵥ w := by
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm (A *ᵥ w) w,dotProduct_comm (A *ᵥ w) (T *ᵥ v),
    symm_dot T ht,Matrix.mulVec_mulVec]
  ring

def total (k g : ℝ) (v w : Vec q) (A T : Mat q) :=
  k*k*g*g+4*k*g*(v ⬝ᵥ w)+2*(v ⬝ᵥ w)*(v ⬝ᵥ w)+2*k*(w ⬝ᵥ A *ᵥ w)+
    2*g*(v ⬝ᵥ T *ᵥ v)+4*(v ⬝ᵥ (T*A) *ᵥ w)+trace (T*A*(T*A))

theorem expand (k g : ℝ) (v w : Vec q) (A T : Mat q) (ht : Tᵀ = T) :
    (g*k+w ⬝ᵥ v)^2 + 2*((g • v + A *ᵥ w) ⬝ᵥ (k • w + T *ᵥ v)) +
      trace ((vecMulVec w v + T*A)*(vecMulVec w v + T*A)) = total k g v w A T := by
  rw [border k g w v A T ht,rank_trace,dotProduct_comm w v,total]
  ring

#print axioms expand

end Quarry
end
end Landau.Sharp
