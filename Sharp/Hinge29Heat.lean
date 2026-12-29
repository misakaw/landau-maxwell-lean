module
public import Sharp.Hinge29Carry
public import Sharp.Hinge29Move
public import Sharp.Intrinsic29Deposit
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
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
def deposit (k : Fin d) (w : Coefs) (θ : ℝ) :=
  diag k (θ^2*w .hotHeat) (θ^2*w .coldHeat)

theorem scale_diag (k : Fin d) (a b c : ℝ) :
    c • diag k a b = diag k (c*a) (c*b) := by
  ext i j
  rw [diag,diag,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,Matrix.diagonal_apply]
  by_cases hi : i=j
  · rw [ite_eq_left hi,ite_eq_left hi,split,split,mul_ite]
  rw [ite_eq_right hi,ite_eq_right hi,mul_zero]

theorem Fixed.carry_diag (ho : Fixed k O) (a b : ℝ) :
    carry O (diag k a b) = diag k a b := by
  rw [carry,ho.diag_comm,mul_assoc,show O*Oᵀ=1 from ho.orth,mul_one]

theorem carry_diag (k : Fin d) (a b c t : ℝ) :
    carry (diag k a b) (diag k c t) = diag k (a^2*c) (b^2*t) := by
  have he : (diag k a b)ᵀ = diag k a b := Matrix.diagonal_transpose _
  rw [carry,he,diag_mul,diag_mul]
  congr 1 <;> ring

/-- Frame taking the intrinsic state to a state in physical coordinates,
with the remaining terminal damping already applied. -/
def toRaw (k : Fin d) (l ξ t r : ℝ) (O : Mat d) :=
  Real.exp (-(t-instant d ξ r)) • (O*frame k l ξ r)

/-- This identity includes vanishing step sizes and the closed face ξ=0. -/
theorem deposit_eq (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (ha : Valid ξ r (θ^2)) (ho : Fixed k O) (t : ℝ) :
    let a := instant d ξ r
    let b := instant d ξ (r+θ^2)
    carry (toRaw k l ξ t (r+θ^2) O) (deposit k (entries d l ξ r θ) θ) =
      diag k (weight t a b -(1-l*ξ)*drift (beta d) t a b)
        (weight t a b +beta d*(1-l*ξ)*drift (beta d) t a b) := by
  dsimp only
  rw [toRaw,carry_scale,carry_mul,frame,deposit,carry_diag,ho.carry_diag,scale_diag,
    hot_deposit hd hl ha,cold_deposit hd hl ha]
  rw [sq (Real.exp _),← Real.exp_add,show -(t-instant d ξ (r+θ^2))+
    -(t-instant d ξ (r+θ^2)) = -2*(t-instant d ξ (r+θ^2)) by ring]
  simp only [Intrinsic.entries,Intrinsic.component,mul_assoc]

#print axioms deposit_eq

end Hinge
end
end Landau.Sharp
