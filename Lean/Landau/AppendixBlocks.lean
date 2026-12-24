module

public import Landau.PlaneCertificate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Appendix A. A separate check of the positive definiteness, every
leading minor and the listed determinants. The matrices are obtained
from exactly the upper triangles used by the planar proof. -/

namespace Landau.Plane
open Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {n : ℕ}

structure VerifiedBlock (M : Matrix (Fin n) (Fin n) ℝ) (v : ℝ) : Prop where
  positive : M.PosDef
  determinant : M.det = v
  leading : ∀ k, ∀ hk : k ≤ n, 0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det

theorem verifyBlock {M U : Matrix (Fin n) (Fin n) ℝ} {D : Fin n → ℝ} {v : ℝ}
    (hfactor : M = Uᴴ * diagonal D * U) (ht : U.IsUpperTriangular)
    (ho : ∀ i, U i i = 1) (hp : ∀ i, 0 < D i) (hv : (∏ i, D i) = v) :
    VerifiedBlock M v := by
  have hu : U.det = 1 := by rw [det_of_isUpperTriangular ht]; simp [ho]
  have hi : IsUnit U := U.isUnit_iff_isUnit_det.mpr (by rw [hu]; exact isUnit_one)
  have hpos : M.PosDef := by
    rw [hfactor]
    exact (PosDef.diagonal hp).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hi)
  refine ⟨hpos,?_,fun k hk => (hpos.submatrix (Fin.castLE_injective hk)).det_pos⟩
  rw [hfactor,det_mul,det_mul,det_conjTranspose,hu,det_diagonal,hv,star_one,one_mul,mul_one]

theorem verifyScalar {x : ℝ} (hx : 0 < x) :
    VerifiedBlock (diagonal (fun _ : Fin 1 => x)) x := by
  have h : (diagonal (fun _ : Fin 1 => x)).PosDef := PosDef.diagonal fun _ => hx
  exact ⟨h,by simp,fun k hk => (h.submatrix (Fin.castLE_injective hk)).det_pos⟩

def Sym2.full (A : Sym2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A.g11, A.g12;
     A.g12, A.g22]

def Sym3.full (A : Sym3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A.g11, A.g12, A.g13;
     A.g12, A.g22, A.g23;
     A.g13, A.g23, A.g33]

def Sym4.full (A : Sym4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A.g11, A.g12, A.g13, A.g14;
     A.g12, A.g22, A.g23, A.g24;
     A.g13, A.g23, A.g33, A.g34;
     A.g14, A.g24, A.g34, A.g44]

def Sym7.full (A : Sym7) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![A.g11, A.g12, A.g13, A.g14, A.g15, A.g16, A.g17;
     A.g12, A.g22, A.g23, A.g24, A.g25, A.g26, A.g27;
     A.g13, A.g23, A.g33, A.g34, A.g35, A.g36, A.g37;
     A.g14, A.g24, A.g34, A.g44, A.g45, A.g46, A.g47;
     A.g15, A.g25, A.g35, A.g45, A.g55, A.g56, A.g57;
     A.g16, A.g26, A.g36, A.g46, A.g56, A.g66, A.g67;
     A.g17, A.g27, A.g37, A.g47, A.g57, A.g67, A.g77]


end
end Landau.Plane
