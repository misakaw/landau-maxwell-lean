module
public import Sharp.TriMoment28Across
public import Sharp.TriMoment28CoMove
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

variable {b : Bool} {N : ℕ} {i j : ℕ} {a : ℝ}

@[simp] theorem mirror_zero (b : Bool) (X : TriGauss.Point) :
    (mirror b *ᵥ X) 0 = X 0 := by
  cases b <;> simp [mirror,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

@[simp] theorem mirror_one (b : Bool) (X : TriGauss.Point) :
    (mirror b *ᵥ X) 1 = (if b then X 2 else -X 1) := by
  cases b <;> simp [mirror,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

@[simp] theorem mirror_two (b : Bool) (X : TriGauss.Point) :
    (mirror b *ᵥ X) 2 = (if b then X 1 else X 2) := by
  cases b <;> simp [mirror,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem Across.vec {A B : TriGauss.Mat} (ha : Across b A B) (X : TriGauss.Point) :
    mirror b *ᵥ (A *ᵥ X) = B *ᵥ (mirror b *ᵥ X) := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,ha]

theorem mirror_inv (b : Bool) (s : ℝ) :
    Across b (scaleInv s) (scaleInv s) := Across.diag b _ rfl

theorem mirror_hot (b : Bool) (q : ℝ) (V W : TriGauss.Point) :
    mirror b *ᵥ hotRate q V W =
      hotRate q (mirror b *ᵥ V) (mirror b *ᵥ W) := by
  rw [hotRate,(mirror_inv _ _).vec,hotRate]
  congr 1
  funext j
  cases b <;> fin_cases j <;>
    simp [rawAxial,axial,logCorr,chartDrift,logRate]
  ring

theorem mirror_mean (b : Bool) (s a : ℝ) (V : TriGauss.Point) :
    mirror b *ᵥ sideMean s V = sideMean s (mirror b *ᵥ V) ∧
    sideMean s (a • V) = a • sideMean s V := by
  unfold sideMean
  rw [Matrix.mulVec_smul,(mirror_inv b s).vec,Matrix.mulVec_smul,smul_comm _ a]
  exact ⟨rfl,rfl⟩

theorem mirror_side (b : Bool) (q : ℝ) (V W : TriGauss.Point) :
    mirror b *ᵥ sideRate q V W =
      sideRate q (mirror b *ᵥ V) (mirror b *ᵥ W) := by
  rw [sideRate,(mirror_mean b _ 1 _).1,sideRate]
  congr 1
  funext j
  cases b <;> fin_cases j <;>
    simp [rawSide,logCorr,chartDrift,logRate]
  ring

theorem side_scale (q a : ℝ) (V W : TriGauss.Point) :
    sideRate q (a • V) (a • W) = a • sideRate q V W := by
  rw [sideRate,sideRate,← (mirror_mean true _ a _).2]
  congr 1
  funext j
  simp [rawSide]
  ring

def Exchange (b : Bool) (i j : ℕ) (a : ℝ) :=
  mirror b *ᵥ initialVec i = a • initialVec j

theorem exchange0 (b : Bool) : Exchange b 0 0 1 := by
  unfold Exchange
  funext j
  cases b <;> fin_cases j <;> simp [initialVec,vec,initial,startState]

theorem reflect1 : Exchange false 1 1 (-1) := by
  unfold Exchange
  funext j
  fin_cases j <;> simp [initialVec,vec,initial,startState]

theorem reflect2 : Exchange false 2 2 1 := by
  unfold Exchange
  funext j
  fin_cases j <;> simp [initialVec,vec,initial,startState]

theorem swap12 : Exchange true 1 2 1 := by
  unfold Exchange
  funext j
  fin_cases j <;> simp [initialVec,vec,initial,startState]

theorem swap21 : Exchange true 2 1 1 := by
  unfold Exchange
  funext j
  fin_cases j <;> simp [initialVec,vec,initial,startState]

theorem Exchange.col_eq (he : Exchange b i j a) (σ : Pattern N) (q : ℝ) :
    mirror b *ᵥ col q N σ i = a • col q N (reword b σ) j := by
  unfold Exchange at he
  rw [col,(Across.linear _ _ _ _ _).vec,he,Matrix.mulVec_smul,col]

end Rotation

#print axioms Rotation.Exchange.col_eq
#print axioms Rotation.mirror_side

end
end Landau.Sharp.TriMoment
