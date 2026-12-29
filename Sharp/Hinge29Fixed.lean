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
structure Fixed (k : Fin d) (A : Mat d) : Prop where
  orth : Orth A
  axis : A *ᵥ e k = e k

theorem Fixed.one (k : Fin d) : Fixed k 1 := ⟨by simp [Orth],Matrix.one_mulVec _⟩

theorem Fixed.mul (ha : Fixed k A) (hb : Fixed k B) : Fixed k (A*B) := by
  refine ⟨ha.orth.mul hb.orth,?_⟩
  rw [← Matrix.mulVec_mulVec,hb.axis,ha.axis]

theorem Fixed.rev (ha : Fixed k A) : Fixed k Aᵀ := by
  refine ⟨ha.orth.rev,?_⟩
  have he := congrArg (fun v => Aᵀ *ᵥ v) ha.axis
  exact he.symm.trans (by rw [Matrix.mulVec_mulVec,ha.orth.reverse,Matrix.one_mulVec])

theorem Fixed.coord (ha : Fixed k A) (x : Space d) : (A *ᵥ x) k = x k := by
  rw [← Roll.basis_dot k (A *ᵥ x),Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    ha.rev.axis,Roll.basis_dot]

theorem Fixed.dot (ha : Fixed k A) (x y : Space d) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,
    ha.orth.reverse,Matrix.one_mulVec]

theorem Fixed.orbit {P : ℕ → Mat d} (hp : ∀ i, Fixed k (P i)) (n : ℕ) :
    Fixed k (Rim.orbit P n) := by
  induction n with
  | zero => exact one k
  | succ i ih => exact (hp i).mul ih

theorem cold_axis (k i j : Fin d) : Roll.cold k i j *ᵥ e k = 0 := by
  rw [Roll.cold]
  split
  · simp
  next h =>
    have hi : i ≠ k := fun he => h (Or.inl he)
    have hj : j ≠ k := fun he => h (Or.inr he)
    rw [blade,Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,
      Roll.basis_dot,Roll.basis_dot]
    simp [e,Ne.symm hi,Ne.symm hj]

theorem cold_fixed (k i j : Fin d) (α : ℝ) :
    Fixed k (turn (Roll.cold k i j) α) := by
  refine ⟨(Roll.cold_simple k i j).orthogonal' _,?_⟩
  simp only [turn,Matrix.add_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,
    Matrix.one_mulVec,cold_axis,Matrix.mulVec_zero,smul_zero,add_zero]

#print axioms Fixed.coord
#print axioms cold_fixed

end Hinge
end
end Landau.Sharp
