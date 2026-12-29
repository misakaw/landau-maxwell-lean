module
public import Sharp.Quarry29Basis
public import Sharp.Quarry29Invoice
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Quarry

open Sill (State)
open Matrix (trace)
open scoped Matrix BigOperators
variable {q : ℕ} (p : Param) (x : State q)

def pk := p 0 + p 1*Sill.tr x.C
def pv : Vec q := p 2 • x.R
def pa : Mat q := 1 + p 3 • MC x
def pg := p 4 + p 5*Sill.tr x.C + p 6*Sill.tr x.D
def pw : Vec q := p 7 • x.R + p 8 • x.U
def pt : Mat q := p 9 • MC x + p 10 • MD x
def pz := p 11*x.H+p 12*x.F
def pj : Vec q := p 11 • x.J

theorem symmA : (pa p x)ᵀ = pa p x := by
  simp only [pa,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,symmC]

theorem symmT : (pt p x)ᵀ = pt p x := by
  simp only [pt,Matrix.transpose_add,Matrix.transpose_smul,symmC,symmD]

theorem swap_c : x.U ⬝ᵥ MC x *ᵥ x.R = x.R ⬝ᵥ MC x *ᵥ x.U := by
  rw [dotProduct_comm,symm_dot _ (symmC x)]

theorem swap_cd : x.R ⬝ᵥ (MD x*MC x) *ᵥ x.R = x.R ⬝ᵥ (MC x*MD x) *ᵥ x.R := by
  rw [← Matrix.mulVec_mulVec,← symm_dot _ (symmD x),dotProduct_comm,
    symm_dot _ (symmC x),Matrix.mulVec_mulVec]

theorem rotate (A B C : Mat q) : trace (A*(B*C)) = trace (B*(C*A)) := by
  rw [Matrix.trace_mul_comm A,Matrix.mul_assoc]

theorem rotate4 (A B C D : Mat q) : trace (A*(B*(C*D))) = trace (B*(C*(D*A))) := by
  rw [Matrix.trace_mul_comm A,Matrix.mul_assoc,Matrix.mul_assoc]

#print axioms swap_cd

end Quarry
end
end Landau.Sharp
