module
public import Sharp.TriMoment28Across
public import Sharp.TriMoment28Wedge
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
open scoped Matrix
open Landau.Velocity (vdot)

abbrev VectorField (N : ℕ) := Pattern N → TriGauss.Point
abbrev TensorField (N : ℕ) := Pattern N → TriGauss.Mat

variable {N : ℕ} {b : Bool} {a d : ℝ}
variable {P : TensorField N} {U V W X Y Z : VectorField N}

/-- Invariance under either of the two generators of signed permutations. -/
def Respects (P : TensorField N) :=
  ∀ b σ, Across b (P σ) (P (reword b σ))

def Carries (b : Bool) (a : ℝ) (U V : VectorField N) :=
  ∀ σ, mirror b *ᵥ U σ = a • V (reword b σ)

def moment (P : TensorField N) (U V : VectorField N) :=
  uniform (fun σ => vdot (U σ) (P σ *ᵥ V σ))

theorem mirror_dot (b : Bool) (X Y : TriGauss.Point) :
    vdot (mirror b *ᵥ X) (mirror b *ᵥ Y) = vdot X Y := by
  change (mirror b *ᵥ X) ⬝ᵥ (mirror b *ᵥ Y) = X ⬝ᵥ Y
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,
    mirror_transpose,mirror_sq,Matrix.one_mulVec]

theorem moment_scale (P : TensorField N) (a d : ℝ) (U V : VectorField N) :
    moment P (a • U) (d • V) = (a*d)*moment P U V := by
  rw [moment,moment,← uniform_scale]
  apply congrArg uniform
  funext σ
  change (a • U σ) ⬝ᵥ (P σ *ᵥ (d • V σ)) = a*d*((U σ) ⬝ᵥ (P σ *ᵥ V σ))
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem moment_left (P : TensorField N) (a : ℝ) (U V : VectorField N) :
    moment P (a • U) V = a*moment P U V := by
  simpa only [one_smul,mul_one] using moment_scale P a 1 U V

theorem moment_right (P : TensorField N) (a : ℝ) (U V : VectorField N) :
    moment P U (a • V) = a*moment P U V := by
  simpa only [one_smul,one_mul] using moment_scale P 1 a U V

theorem moment_add_left (P : TensorField N) (U V W : VectorField N) :
    moment P (U+V) W = moment P U W + moment P V W := by
  rw [moment,moment,moment,← uniform_add]
  exact congrArg uniform (funext fun _ => add_dotProduct _ _ _)

theorem moment_add_right (P : TensorField N) (U V W : VectorField N) :
    moment P U (V+W) = moment P U V + moment P U W := by
  rw [moment,moment,moment,← uniform_add]
  apply congrArg uniform
  funext σ
  change U σ ⬝ᵥ (P σ *ᵥ (V σ + W σ)) = U σ ⬝ᵥ (P σ *ᵥ V σ) + U σ ⬝ᵥ (P σ *ᵥ W σ)
  rw [Matrix.mulVec_add,dotProduct_add]

theorem Respects.symmetry (hp : Respects P) (hu : Carries b a U X) (hv : Carries b d V Y) :
    moment P U V = a*d*moment P X Y := by
  rw [← moment_scale,moment,moment,← average_reword b
    (fun σ => vdot ((a • X) σ) (P σ *ᵥ (d • Y) σ))]
  apply congrArg uniform
  funext σ
  rw [← mirror_dot b,Matrix.mulVec_mulVec,hp b σ,← Matrix.mulVec_mulVec,hu,hv]
  rfl

theorem Respects.left_zero (hp : Respects P) (hu : Carries false (-1) U U)
    (hv : Carries false 1 V V) : moment P U V = 0 := by
  linarith only [hp.symmetry hu hv]

theorem Respects.right_zero (hp : Respects P) (hu : Carries false 1 U U)
    (hv : Carries false (-1) V V) : moment P U V = 0 := by
  linarith only [hp.symmetry hu hv]

end Rotation

#print axioms Rotation.Respects.symmetry

end
end Landau.Sharp.TriMoment
