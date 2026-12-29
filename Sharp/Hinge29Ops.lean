module
public import Sharp.Hinge29Fixed
public import Sharp.Hinge29Block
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
theorem Fixed.diag_comm (ho : Fixed k O) (a b : ℝ) :
    O*diag k a b = diag k a b*O := by
  rw [diag_combo,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,mul_one,one_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,ho.axis,
    ← Matrix.mulVec_transpose,ho.rev.axis]

theorem Fixed.blade (ho : Fixed k O) (x : Space d) :
    O*Roll.blade (e k) (Oᵀ *ᵥ x) = Roll.blade (e k) x * O := by
  have hh : O *ᵥ (Oᵀ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec,show O * Oᵀ = 1 from ho.orth,Matrix.one_mulVec]
  rw [Roll.blade,Roll.blade,mul_sub,sub_mul,Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,ho.axis,hh,← Matrix.mulVec_transpose,
    ← Matrix.mulVec_transpose,ho.rev.axis]

theorem Fixed.hot_comm (ho : Fixed k O) (x : Space d) (α : ℝ) :
    turn (Roll.blade (e k) x) α * O = O * turn (Roll.blade (e k) (Oᵀ *ᵥ x)) α := by
  have h := ho.blade x
  simp only [turn,mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [← mul_assoc O, h, mul_assoc _ O, h,← mul_assoc]


theorem block_scale (k : Fin d) (u : Space d) (a b c t h r : ℝ) :
    r • block k u a b c t h = block k u (r*a) (r*b) (r*c) (r*t) (r*h) := by
  have he : r • diag k a b = diag k (r*a) (r*b) := by
    ext i j
    rw [diag,diag,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,Matrix.diagonal_apply]
    by_cases hi : i=j
    · rw [ite_eq_left hi,ite_eq_left hi,split,split,mul_ite]
    rw [ite_eq_right hi,ite_eq_right hi,mul_zero]
  simp only [block,smul_add,he,smul_smul]

theorem block_left (hu : u k = 0) (a b c t h r s : ℝ) :
    diag k r s * block k u a b c t h =
      block k u (r*a) (s*b) (r*c) (s*t) (s*h) := by
  simp only [block,mul_add,Matrix.mul_smul,diag_mul,Matrix.mul_vecMulVec,diag_axis,
    diag_off hu,Matrix.smul_vecMulVec,smul_smul]
  rw [mul_comm c r,mul_comm t s,mul_comm h s]

theorem vec_diag (x : Space d) (k : Fin d) (a b : ℝ) :
    x ᵥ* diag k a b = diag k a b *ᵥ x := by
  rw [← Matrix.mulVec_transpose,diag,Matrix.diagonal_transpose]

theorem block_right (hu : u k = 0) (a b c t h r s : ℝ) :
    block k u a b c t h * diag k r s =
      block k u (a*r) (b*s) (c*s) (t*r) (h*s) := by
  simp only [block,add_mul,Matrix.smul_mul,diag_mul,Matrix.vecMulVec_mul,vec_diag,
    diag_off hu,diag_axis,Matrix.vecMulVec_smul,smul_smul]

theorem turn_block (hu : u k = 0) (hn : u ⬝ᵥ u = 1) (α : ℝ) :
    turn (blade (e k) u) α = block k u (Real.cos α) 1
      (Real.sin α) (-Real.sin α) (Real.cos α-1) := by
  have he : e k ⬝ᵥ e k = 1 := by rw [Roll.basis_dot];simp [e]
  rw [turn,Roll.blade_sq he hn ((Roll.basis_dot k u).trans hu),blade,block,
    diag_combo,one_smul,smul_sub,smul_neg,smul_add,neg_smul,
    show 1-Real.cos α = -(Real.cos α-1) by ring,neg_smul,neg_smul]
  abel

#print axioms Fixed.hot_comm
#print axioms block_left
#print axioms block_right
#print axioms turn_block

end Hinge
end
end Landau.Sharp
