module
public import Sharp.TriMoment28Flow
public import Sharp.TriGauss28Data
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

def vec (w : State) : Point := ![w 0,w 1,w 2]
def dvec (w : State) : Point := ![w 3,w 4,w 5]

def sym (a b c d e : ℝ) : Mat := !![a,b,c; b,d,e; c,e,-a-d]

def mat (w : State) := sym (w 6) (w 7) (w 8) (w 9) (w 10)
def dmat (w : State) := sym (w 0) (w 1) (w 2) (w 3) (w 4)

def source : Mat := !![-1,0,0; 0,1/2,0; 0,0,1/2]

def turn (j : Bool) (r e : ℝ) : Mat :=
  if j then !![r,-e,0; e,r,0; 0,0,1] else !![r,0,-e; 0,1,0; e,0,r]

def damp (j : Bool) (h e : ℝ) : Mat := rho h • turn j (rho h) e
def forcing (q h : ℝ) := q^12*rho h^2*(1-rho h^4)/2

theorem turn_flip (j : Bool) (r e : ℝ) :
    (turn j r e)ᵀ = turn j r (-e) := by
  ext i k
  cases j <;> fin_cases i <;> fin_cases k <;> simp [turn]

theorem turn_unit (j : Bool) {r e : ℝ} (he : r^2+e^2 = 1) :
    (turn j r e)ᵀ * turn j r e = 1 := by
  ext i k
  cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [turn,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> linarith only [he]

theorem damp_unit (j : Bool) {h e : ℝ} (he : e^2=h*factor h) :
    (damp j h e)ᵀ * damp j h e = rho h^2 • (1 : Mat) := by
  rw [damp,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,turn_unit j (circle _ _ he),
    smul_smul,sq]

theorem damp_right (j : Bool) {h e : ℝ} (he : e^2=h*factor h) :
    damp j h e * (damp j h e)ᵀ = rho h^2 • (1 : Mat) := by
  have hf : (damp j h e)ᵀ = damp j h (-e) := by
    rw [damp,Matrix.transpose_smul,turn_flip,damp]
  have ht := damp_unit j (show (-e)^2=h*factor h by rw [neg_sq,he])
  rwa [← hf,Matrix.transpose_transpose] at ht

end Rotation

#print axioms Rotation.damp_unit

end
end Landau.Sharp.TriMoment
