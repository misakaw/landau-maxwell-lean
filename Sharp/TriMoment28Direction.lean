module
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

open Arc (lost)
open scoped Matrix

def sample (q : ℝ) (N i : ℕ) (v : TriGauss.Point) (f : TriGauss.Point → ℝ) :=
  uniform (fun σ : Pattern i => f (linear q N i σ *ᵥ v))

def four (h : ℝ) (f : TriGauss.Point → ℝ) (V : TriGauss.Point) :=
  ((f (applyLetter (true,true) h *ᵥ V) + f (applyLetter (true,false) h *ᵥ V))/2+
   (f (applyLetter (false,true) h *ᵥ V) + f (applyLetter (false,false) h *ᵥ V))/2)/2

theorem sample_zero (q : ℝ) (N : ℕ) (v : TriGauss.Point) (f : TriGauss.Point → ℝ) :
    sample q N 0 v f = f v := by
  simp [sample,linear,uniform]

theorem sample_next (q : ℝ) (N i : ℕ) (v : TriGauss.Point) (f : TriGauss.Point → ℝ) :
    sample q N (i+1) v f = sample q N i v (four (lost q N i) f) := by
  rw [sample,uniform_succ,sample]
  apply congrArg uniform
  funext σ
  simp only [linear,Fin.cons_zero,Fin.cons_succ,← Matrix.mulVec_mulVec,four]

def pole2 (v : TriGauss.Point) := v 0 ^ 2
def pole4 (v : TriGauss.Point) := v 0 ^ 4

theorem pole_step (a : Choice) (h : ℝ) (v : TriGauss.Point) :
    (applyLetter a h *ᵥ v) 0 =
      rho h * (rho h * v 0 - signSine a.2 h * (if a.1 then v 1 else v 2)) := by
  rcases a with ⟨b,c⟩
  cases b <;> simp [applyLetter,damp,turn,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem four_mean (h : ℝ) (v w : TriGauss.Point) :
    four h (pairing w) v = rho h*((1+rho h)/2)*pairing w v := by
  simp [four,pairing,applyLetter,damp,turn,signSine,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem four_square (hh : h ∈ Icc (0:ℝ) 1) (v : TriGauss.Point) :
    four h pole2 v = rho h^2*((rho h^2-(1-rho h^2)/2)*pole2 v+
      (1-rho h^2)/2*lengthSq v) := by
  have he : sine h ^ 2 = 1-rho h^2 := (sine_sq hh).trans (squared_sine h)
  simp [four,pole2,pole_step,signSine,lengthSq]
  linear_combination (rho h^2/2 * (v 1^2+v 2^2)) * he

theorem four_fourth (hh : h ∈ Icc (0:ℝ) 1) (v : TriGauss.Point) :
    four h pole4 v = rho h^4*(rho h^4*pole4 v +
      3*rho h^2*(1-rho h^2)*pole2 v*transverse v +
      (1-rho h^2)^2/2*(v 1^4+v 2^4)) := by
  have he : sine h ^ 2 = 1-rho h^2 := (sine_sq hh).trans (squared_sine h)
  have he' := congrArg (fun x => x^2) he
  simp [four,pole4,pole_step,signSine,pole2,transverse]
  linear_combination (rho h^4*3*rho h^2*v 0^2*(v 1^2+v 2^2))*he +
    (rho h^4/2*(v 1^4+v 2^4))*he'

end Rotation

#print axioms Rotation.four_square
#print axioms Rotation.four_fourth

end
end Landau.Sharp.TriMoment
