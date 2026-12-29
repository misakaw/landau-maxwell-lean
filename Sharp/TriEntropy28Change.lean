module
public import Sharp.TriEntropy28Frame
public import Sharp.TriEntropy28Probe
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open TriMoment TriMoment.Rotation
variable {L : Point3} {Q : TriGauss.Mat} {C : Fin n → TriGauss.Mat}

def changeVec (L X : Point3) := Matrix.diagonal L *ᵥ X
def changeCov (L : Point3) (Q : TriGauss.Mat) := Matrix.diagonal L * Q * Matrix.diagonal L

theorem change_coord (L X : Point3) (j : Fin 3) : changeVec L X j = L j * X j :=
  Matrix.mulVec_diagonal _ _ _

theorem change_entry (L : Point3) (Q : TriGauss.Mat) (j k : Fin 3) :
    changeCov L Q j k = L j * Q j k * L k := by
  rw [changeCov,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem change_inj (hl : ∀ i, 0 < L i) : Function.Injective (changeVec L) := by
  intro x y h
  funext j
  have he := congrFun h j
  rw [change_coord,change_coord] at he
  exact mul_left_cancel₀ (hl j).ne' he

theorem change_spd (hl : ∀ i, 0 < L i) (h : Q.PosDef) : (changeCov L Q).PosDef := by
  have hh : Function.Injective (Matrix.diagonal L).mulVec := change_inj hl
  simpa [changeCov] using h.conjTranspose_mul_mul_same hh

theorem Proper.change (h : Proper w C) (hl : ∀ i, 0 < L i) :
    Proper w (fun i => changeCov L (C i)) :=
  ⟨h.wt,h.tot,fun i => change_spd hl (h.spd i)⟩

theorem change_symm (h : Q.IsSymm) (L : Point3) : (changeCov L Q).IsSymm := by
  show (changeCov L Q)ᵀ = _
  rw [changeCov,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,h.eq,
    Matrix.mul_assoc]

theorem change_score (hl : ∀ i, 0 < L i) (h : Q.PosDef) (Y X : Point3) :
    changeVec L (score (changeCov L Q) (changeVec L Y) (changeVec L X)) =
      score Q Y X := by
  let Z := score (changeCov L Q) (changeVec L Y) (changeVec L X)
  have hz : changeVec L (Q *ᵥ changeVec L Z) = changeVec L (X-Y) := by
    change Matrix.diagonal L *ᵥ (Q *ᵥ (Matrix.diagonal L *ᵥ Z)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    change changeCov L Q *ᵥ ((changeCov L Q)⁻¹ *ᵥ (changeVec L X - changeVec L Y)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (change_spd hl h).det_pos.ne'),Matrix.one_mulVec]
    exact (Matrix.mulVec_sub _ _ _).symm
  have hh := congrArg (Matrix.mulVec Q⁻¹) (change_inj hl hz)
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    Matrix.one_mulVec] at hh
  exact hh

#print axioms change_score

end TriEntropy
end
end Landau.Sharp
