module

public import Landau.ImageMeasure
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-! Principal axes are chosen by the real spectral theorem. -/

namespace Landau.Velocity.Principal
open MeasureTheory Matrix
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev Frame (d : ℕ) := ↥(unitary (Mat d))

variable (R : Frame d) (c : Space d) {b : ℝ}

theorem transpose_left : R.valᵀ * R.val = 1 := by
  simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
    using Unitary.coe_star_mul_self R

theorem transpose_right : R.val * R.valᵀ = 1 := by
  simpa only [Unitary.coe_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self R

theorem frame_dot (x y : Space d) : vdot (R.val *ᵥ x) (R.val *ᵥ y) = vdot x y := by
  change (R.val *ᵥ x) ⬝ᵥ (R.val *ᵥ y) = x ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,transpose_left,Matrix.vecMul_one]

def frameLinear (hb : 0 < b) : Space d ≃ₗ[ℝ] Space d where
  toFun x := b • R.val *ᵥ x
  invFun y := b⁻¹ • R.valᵀ *ᵥ y
  map_add' x y := by rw [Matrix.mulVec_add,smul_add]
  map_smul' k x := by rw [Matrix.mulVec_smul,smul_comm]; rfl
  left_inv x := by
    simp only [Matrix.mulVec_smul,Matrix.mulVec_mulVec,transpose_left,Matrix.one_mulVec,
      inv_smul_smul₀ hb.ne']
  right_inv y := by
    simp only [Matrix.mulVec_smul,Matrix.mulVec_mulVec,transpose_right,Matrix.one_mulVec,
      smul_inv_smul₀ hb.ne']

def change (hb : 0 < b) : Similarity d where
  L := (frameLinear R hb).toContinuousLinearEquiv
  offset := -(frameLinear R hb c)
  factor := b^2
  pos := pow_pos hb 2
  dot x y := by
    change vdot (b • R.val *ᵥ x) (b • R.val *ᵥ y) = _
    rw [vdot_smul,frame_dot,sq]

theorem apply_change (hb : 0 < b) (x : Space d) :
    (change R c hb).act x = b • R.val *ᵥ (x-c) := by
  change frameLinear R hb x + -frameLinear R hb c = frameLinear R hb (x-c)
  rw [map_sub,sub_eq_add_neg]

theorem square_change (hb : 0 < b) (x : Space d) :
    r2 ((change R c hb).act x) = b^2 * r2 (x-c) := by
  rw [apply_change,r2_smul,← vdot_self,frame_dot,vdot_self]

theorem diagonal_frame (A : Mat d) (hA : A.IsHermitian) :
    ∃ R : Frame d, ∀ i j : Fin d, i ≠ j → (R.val * A * R.valᵀ) i j = 0 := by
  let Q := star hA.eigenvectorUnitary
  have he := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at he
  refine ⟨Q,?_⟩
  intro i j hij
  exact (congrArg (fun M : Mat d => M i j) he).trans (Matrix.diagonal_apply_ne _ hij)

end
end Landau.Velocity.Principal
