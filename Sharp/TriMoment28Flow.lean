module
public import Sharp.TriMoment28Rule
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

/-- Coefficients of the step itself and of the motion of the step
with its input held fixed. -/
def main (q h e : ℝ) : Coeff :=
  let B := even q h
  let C := odd h
  ⟨1+h*B.d₁,1+h*B.d₂,1+h*B.d₃,1+h*B.d₄,h*B.jump,
    e*C.turn₁,e*C.turn₂,e*C.turn₃,h*B.source⟩

def dot (q h e : ℝ) : Coeff :=
  let B := dotEven q h
  let C := dotOdd q h
  ⟨h*B.d₁,h*B.d₂,h*B.d₃,h*B.d₄,h*B.jump,
    e*C.turn₁,e*C.turn₂,e*C.turn₃,h*B.source⟩

theorem main_eq (q h e : ℝ) :
    main q h e = ⟨rho h,rho h^2,rho h^3,rho h^4,rho h^2*(1-rho h^2),
      e*rho h,e*rho h^2,e*rho h^3,q^12*rho h^2*(1-rho h^4)/2⟩ := by
  simp only [main,even,odd,injection_step]
  simp only [factor,rho]
  congr 1 <;> ring

theorem dot_eq (q h e : ℝ) (hh : h ≤ 1) :
    dot q h e = ⟨-2*q*h*rho h,-4*q*h*rho h^2,-6*q*h*rho h^3,-8*q*h*rho h^4,
      -4*q*h*rho h^2*(1-2*rho h^2), e*rho h*(speed q h-2*q*h),
      e*rho h^2*(speed q h-4*q*h),e*rho h^3*(speed q h-6*q*h),
      (-12*(1-q)-4*q*h)*(q^12*rho h^2*(1-rho h^4)/2)+4*q^13*h*rho h^6⟩ := by
  have hp : h*factor h = 1-rho h^2 := by unfold rho factor; ring
  have hf : factor h * speed q h = 2*q*rho h^2 := by
    rw [speed,← mul_div_assoc,mul_div_cancel_left₀ _ (factor_pos hh).ne']
  simp only [dot,dotEven,dotOdd]
  congr 1 <;> first | ring1 |
    linarith only [congrArg (fun v => v*h*rho h^2) hf,congrArg (fun v => q*h*rho h^2*v) hp,
      congrArg (fun v => (-12*(1-q)-4*q*h)*v) (injection_step q h)]

theorem step_eq (m : Mode) (j : Bool) (q h e : ℝ) (w : State) (i : Coord)
    (ht : m = .covariance → i.val = 5 → w i = 0) :
    rule.step m j q h e w i = update (main q h e) (dot q h e) m j 1 w i := by
  cases m <;> cases j <;> fin_cases i <;>
    norm_num [rule,Scheme.step,jet,Jet.eval,update,Coeff.column,Coeff.matrix,
      main,dot,even,odd,dotEven,dotOdd] at ht ⊢ <;> first | ring1 | exact ht

end Rotation

#print axioms Rotation.step_eq

end
end Landau.Sharp.TriMoment
