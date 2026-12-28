module
public import Sharp.TriMoment28Rotation
public import Mathlib.Tactic.FinCases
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

theorem Coeff.col_scale (B : Coeff) (j : Bool) (a b c t : ℝ) (i : ℕ) :
    B.column j (t*a) (t*b) (t*c) i = t*B.column j a b c i := by
  cases j <;> unfold column <;> split <;> norm_num <;> ring

theorem Coeff.mat_scale (B : Coeff) (j : Bool) (k a b c d e t : ℝ) (i : ℕ) :
    B.matrix j (t*k) (t*a) (t*b) (t*c) (t*d) (t*e) i = t*B.matrix j k a b c d e i := by
  cases j <;> unfold matrix <;> split <;> norm_num <;> ring

theorem update_scale (B C : Coeff) (m : Mode) (j : Bool) (k : ℝ) (w : State)
    (t : ℝ) (i : Coord) :
    update B C m j (t*k) (t • w) i = t*update B C m j k w i := by
  have h0 := B.mat_scale j 0 (w 0) (w 1) (w 2) (w 3) (w 4) t i.val
  rw [mul_zero] at h0
  simp only [update,Pi.smul_apply,smul_eq_mul,Coeff.col_scale,Coeff.mat_scale,h0]
  split_ifs <;> ring

theorem homogeneous (m : Mode) (j : Bool) (q h k : ℝ) (w : State)
    (t : ℝ) (i : Coord) :
    jet m j q h (t*k) (t • w) i = (jet m j q h k w i).scale t := by
  simp only [jet,Jet.scale,Pi.smul_apply,smul_eq_mul,update_scale]

theorem drift_pair (m : Mode) (q : ℝ) (w : State) (i : Coord) :
    (jet m true q 0 1 w i).drift + (jet m false q 0 1 w i).drift =
      action m q (lift w) i.val := by
  cases m <;> fin_cases i <;>
    norm_num [jet,update,Coeff.matrix,Coeff.column,even,dotEven,rho,speed,injection,
      factor,action,lift,ix,Fin.ofNat] <;> ring

theorem noise_eq (m : Mode) (j : Bool) (q : ℝ) (w : State) (i : Coord) :
    2*(jet m j q 0 1 w i).noise = noise m j q (lift w) i.val := by
  cases m <;> cases j <;> fin_cases i <;>
    norm_num [jet,update,Coeff.matrix,Coeff.column,odd,dotOdd,rho,speed,
      factor,noise,lift,ix,Fin.ofNat] <;> ring

end Rotation

#print axioms Rotation.drift_pair
#print axioms Rotation.noise_eq

end
end Landau.Sharp.TriMoment
