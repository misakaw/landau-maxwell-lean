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
def split (k : Fin d) (a b : ℝ) (i : Fin d) := if i=k then a else b
def diag (k : Fin d) (a b : ℝ) := Matrix.diagonal (split k a b)

/-- A scalar on each coordinate block, plus three rank-one terms. -/
def block (k : Fin d) (u : Space d) (a b c t h : ℝ) :=
  diag k a b + c • vecMulVec (e k) u + t • vecMulVec u (e k) + h • vecMulVec u u

theorem block_entry (k : Fin d) (u : Space d) (a b c t h : ℝ) (i j : Fin d) :
    block k u a b c t h i j = (if i=j then split k a b i else 0) +
      c*(e k i*u j) + t*(u i*e k j) + h*(u i*u j) := by
  simp only [block,diag,Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,smul_eq_mul]

theorem diag_axis (k : Fin d) (a b : ℝ) : diag k a b *ᵥ e k = a • e k := by
  funext i
  rw [diag,Matrix.mulVec_diagonal]
  by_cases hi : i=k
  · simp [split,e,hi]
  simp [e,Ne.symm hi]

theorem diag_off (hu : u k = 0) (a b : ℝ) : diag k a b *ᵥ u = b • u := by
  funext i
  rw [diag,Matrix.mulVec_diagonal]
  by_cases hi : i=k
  · simp [hi,hu]
  simp [split,hi]

theorem diag_mul (k : Fin d) (a b c t : ℝ) :
    diag k a b * diag k c t = diag k (a*c) (b*t) := by
  ext i j
  rw [diag,diag,Matrix.diagonal_mul,diag,Matrix.diagonal_apply,Matrix.diagonal_apply]
  by_cases hij : i=j
  · subst j
    by_cases hi : i=k <;> simp [split,hi]
  simp [hij]

theorem diag_combo (k : Fin d) (a b : ℝ) :
    diag k a b = b • (1 : Mat d) + (a-b) • vecMulVec (e k) (e k) := by
  ext i j
  simp only [diag,Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hi : i=k
  · subst i
    by_cases hj : j=k
    · simp [hj,split,e]
    simp [e,Ne.symm hj]
  by_cases hij : i=j
  · subst j
    simp [split,e,hi,Ne.symm hi]
  simp [e,Ne.symm hi,hij]

theorem block_mulVec (k : Fin d) (u x : Space d) (a b c t h : ℝ) (i : Fin d) :
    (block k u a b c t h *ᵥ x) i = split k a b i*x i +
      c*(e k i*(u ⬝ᵥ x))+t*(u i*x k)+h*(u i*(u ⬝ᵥ x)) := by
  simp only [block,diag,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_diagonal,
    Matrix.vecMulVec_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Roll.basis_dot]
  rfl

#print axioms diag_combo
#print axioms block_mulVec

end Hinge
end
end Landau.Sharp
