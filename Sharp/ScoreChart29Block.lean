module
public import Sharp.ScoreChart29Units
public import Sharp.FrameLaw29Parts
public import Sharp.AlignOrthogonal28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}
open Hinge (Fixed)
open FrameLaw (matrix Frame fixed)
open Flex (Mat)
variable {A D : Mat (q+1)}

def block (k : Fin (q+1)) (A : Mat (q+1)) : Mat q :=
  Matrix.of (fun i j => A (k.succAbove i) (k.succAbove j))

theorem column (ha : Fixed k A) (i : Fin q) : A (k.succAbove i) k = 0 := by
  have he := congrFun ha.axis (k.succAbove i)
  simpa [Matrix.mulVec,dotProduct,e,Ne.symm (Fin.succAbove_ne k i)] using he

theorem projection (ha : Fixed k A) (x : Space (q+1)) :
    side k (A *ᵥ x) = block k A *ᵥ side k x := by
  funext i
  change (∑ j, A (k.succAbove i) j*x j) = _
  rw [Fin.sum_univ_succAbove _ k,column ha,zero_mul,zero_add]
  rfl

theorem block_mul (ha : Fixed k A) (D : Mat (q+1)) :
    block k (A*D) = block k A * block k D := by
  ext i j
  change (A*D) (k.succAbove i) (k.succAbove j) = _
  rw [Matrix.mul_apply,Fin.sum_univ_succAbove _ k,column ha,zero_mul,zero_add]
  rfl

theorem block_one (k : Fin (q+1)) : block k 1 = 1 := by
  ext i j
  simp [block,Matrix.one_apply,Fin.succAbove_inj]

theorem block_orth (ha : Fixed k A) : Rim.Orth (block k A) := by
  change block k A*block k Aᵀ = 1
  rw [← block_mul ha,show A*Aᵀ=1 from ha.orth,block_one]

def linear (ha : Fixed k A) : Space q ≃ₗ[ℝ] Space q where
  toFun := (block k A *ᵥ ·)
  invFun := ((block k A)ᵀ *ᵥ ·)
  left_inv x := by dsimp only; rw [Matrix.mulVec_mulVec,(block_orth ha).reverse,Matrix.one_mulVec]
  right_inv x := by dsimp only; rw [Matrix.mulVec_mulVec,show block k A*(block k A)ᵀ=1 from block_orth ha,Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add _ _ _
  map_smul' r x := Matrix.mulVec_smul _ _ _

def orthogonal (ha : Fixed k A) := (linear ha).toContinuousLinearEquiv

theorem block_isometry (ha : Fixed k A) : Align.Orthogonal (orthogonal ha) := by
  intro u w
  change (block k A *ᵥ u) ⬝ᵥ (block k A *ᵥ w) = u ⬝ᵥ w
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,
    (block_orth ha).reverse,Matrix.one_mulVec]

#print axioms projection
#print axioms block_isometry

end ScoreChart
end
end Landau.Sharp
