module
public import Sharp.TriMoment28Maps
public import Mathlib.Analysis.Matrix.Order
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open TriGauss
open scoped Matrix MatrixOrder

/-- Simultaneous lower and upper bounds for all directions. -/
def Between (a b : ℝ) (P : Mat) : Prop := a • (1 : Mat) ≤ P ∧ P ≤ b • (1 : Mat)

variable {a b c d : ℝ} {P Q : Mat}

theorem sandwich (T : Mat) (h : P ≤ Q) :
    T*P*Tᵀ ≤ T*Q*Tᵀ := by
  have hu := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same T
  apply Matrix.le_iff.mpr
  simpa [Matrix.mul_sub,Matrix.sub_mul] using hu

theorem Between.add (hp : Between a b P) (hq : Between c d Q) :
    Between (a+c) (b+d) (P+Q) := by
  unfold Between
  rw [add_smul,add_smul]
  exact ⟨add_le_add hp.1 hq.1,add_le_add hp.2 hq.2⟩

theorem scale_le (h : P ≤ Q) (hc : 0 ≤ c) : c • P ≤ c • Q := by
  apply Matrix.le_iff.mpr
  rw [← smul_sub]
  exact (Matrix.le_iff.mp h).smul hc

theorem Between.scale (hp : Between a b P) (hc : 0 ≤ c) :
    Between (c*a) (c*b) (c • P) := by
  unfold Between
  rw [← smul_smul,← smul_smul]
  exact ⟨scale_le hp.1 hc,scale_le hp.2 hc⟩

theorem Between.rotate (hp : Between a b P) (T : Mat) (ht : T*Tᵀ = c • (1 : Mat)) :
    Between (a*c) (b*c) (T*P*Tᵀ) := by
  have hd (z : ℝ) : T*(z • (1 : Mat))*Tᵀ = (z*c) • (1 : Mat) := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ht,smul_smul]
  have hu := sandwich T hp.1
  have hv := sandwich T hp.2
  rw [hd] at hu hv
  exact ⟨hu,hv⟩

theorem Between.pos (hp : Between a b P) (ha : 0 < a) : P.PosDef := by
  have h : (a • (1 : Mat)).PosDef := Matrix.PosDef.one.smul ha
  simpa using h.add_posSemidef (Matrix.le_iff.mp hp.1)

theorem between_source : Between (-1) (1/2) source := by
  have h₁ : source - (-1:ℝ) • (1 : Mat) =
      Matrix.diagonal ![(0:ℝ),3/2,3/2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [source,Matrix.diagonal_apply,Matrix.one_apply]
  have h₂ : (1/2:ℝ) • (1 : Mat) - source =
      Matrix.diagonal ![(3/2:ℝ),0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [source,Matrix.diagonal_apply,Matrix.one_apply]
  constructor
  · apply Matrix.le_iff.mpr
    rw [h₁]
    exact Matrix.PosSemidef.diagonal (by intro i;fin_cases i <;> norm_num)
  apply Matrix.le_iff.mpr
  rw [h₂]
  exact Matrix.PosSemidef.diagonal (by intro i;fin_cases i <;> norm_num)

end Rotation

#print axioms Rotation.between_source
#print axioms Rotation.Between.rotate

end
end Landau.Sharp.TriMoment
