module
public import Sharp.TriMoment28Maps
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
open TriGauss

def matResult (B : Coeff) (j : Bool) (w : State) : Mat :=
  let r := B.matrix j 1 (w 6) (w 7) (w 8) (w 9) (w 10)
  sym (r 0) (r 1) (r 2) (r 3) (r 4)

def vecResult (B : Coeff) (j : Bool) (w : State) : Point :=
  let r := B.column j (w 0) (w 1) (w 2)
  ![r 0,r 1,r 2]

theorem state_mat (m : Mode) (j : Bool) (q h e : ℝ) (w : State) :
    mat (rule.step m j q h e w) = matResult (main q h e) j w := by
  have hs (i : Coord) (hi : i.val ≠ 5) := step_eq m j q h e w i (fun _ h₅ => (hi h₅).elim)
  rw [mat,hs 6 (by decide),hs 7 (by decide),hs 8 (by decide),hs 9 (by decide),hs 10 (by decide)]
  rfl

theorem state_vec (j : Bool) (q h e : ℝ) (w : State) :
    vec (rule.step .column j q h e w) = vecResult (main q h e) j w := by
  have hs (i : Coord) := step_eq .column j q h e w i (by simp)
  rw [vec,hs,hs,hs]
  rfl

theorem vec_step (j : Bool) {e : ℝ} (q h : ℝ) (w : State) :
    vec (rule.step .column j q h e w) = damp j h e *ᵥ vec w := by
  rw [state_vec,main_eq]
  funext i
  cases j <;> fin_cases i <;>
    norm_num [vecResult,Coeff.column,damp,turn,vec,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;>
    ring

theorem mat_step (m : Mode) (j : Bool) {e : ℝ} (q h : ℝ) (w : State) (he : e^2=h*factor h) :
    mat (rule.step m j q h e w) =
      damp j h e * mat w * (damp j h e)ᵀ + forcing q h • source := by
  rw [state_mat,main_eq,show (damp j h e)ᵀ=damp j h (-e) by rw [damp,Matrix.transpose_smul,turn_flip,damp]]
  have hu := circle _ _ he
  have h₁ := congrArg (fun s => s*rho h^2*w 6) hu
  have h₂ := congrArg (fun s => s*rho h^2*w 9) hu
  have h₃ := congrArg (fun s => s*rho h^2*w 7) hu
  have h₄ := congrArg (fun s => s*rho h^2*w 8) hu
  ext i k
  cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [matResult,Coeff.matrix,mat,sym,damp,turn,source,forcing,Matrix.mul_apply,
      Fin.sum_univ_succ] <;> linarith only [h₁,h₂,h₃,h₄]

end Rotation

#print axioms Rotation.mat_step
#print axioms Rotation.vec_step

end
end Landau.Sharp.TriMoment
