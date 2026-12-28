module
public import Sharp.TriMoment28Scheme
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

/-- Linear part and forcing of a damped plane rotation. The first four
entries carry the damping powers, jump the square of the sine, and
turn₁–turn₃ the odd terms. -/
structure Coeff where
  d₁ : ℝ
  d₂ : ℝ
  d₃ : ℝ
  d₄ : ℝ
  jump : ℝ
  turn₁ : ℝ
  turn₂ : ℝ
  turn₃ : ℝ
  source : ℝ

def rho (h : ℝ) := (1-h)^2
def speed (q h : ℝ) := 2*q*rho h^2/factor h
def injection (q h : ℝ) := q^12 * rho h^2 * factor h * (1+rho h^2) / 2

def even (q h : ℝ) : Coeff :=
  ⟨-(2-h),-factor h,-(2-h)*(1+rho h+rho h^2),-factor h*(1+rho h^2),
    rho h^2*factor h,0,0,0,injection q h⟩

def dotEven (q h : ℝ) : Coeff :=
  ⟨-2*q*rho h,-4*q*rho h^2,-6*q*rho h^3,-8*q*rho h^4,
    rho h^2*factor h*(2*speed q h-4*q*h),0,0,0,
    (-12*(1-q)-4*q*h)*injection q h + 4*q^13*rho h^6⟩

def odd (h : ℝ) : Coeff := ⟨0,0,0,0,0,rho h,rho h^2,rho h^3,0⟩
def dotOdd (q h : ℝ) : Coeff :=
  ⟨0,0,0,0,0,rho h*(speed q h-2*q*h),rho h^2*(speed q h-4*q*h),
    rho h^3*(speed q h-6*q*h),0⟩

def Coeff.column (B : Coeff) (j : Bool) (a b c : ℝ) (i : ℕ) :=
  match i with
  | 0 => B.d₂*a-B.turn₁*(if j then b else c)
  | 1 => if j then B.d₂*b+B.turn₁*a else B.d₁*b
  | _ => if j then B.d₁*c else B.d₂*c+B.turn₁*a

def Coeff.matrix (B : Coeff) (j : Bool) (k a b c d e : ℝ) (i : ℕ) :=
  match i with
  | 0 => B.d₄*a+B.jump*(if j then d else -a-d) -
      2*B.turn₃*(if j then b else c)-B.source*k
  | 1 => if j then (B.d₄-B.jump)*b+B.turn₃*(a-d) else B.d₃*b-B.turn₂*e
  | 2 => if j then B.d₃*c-B.turn₂*e else (B.d₄-B.jump)*c+B.turn₃*(a-(-a-d))
  | 3 => (if j then B.d₄*d+B.jump*a+2*B.turn₃*b else B.d₂*d) + B.source*k/2
  | _ => B.d₃*e+B.turn₂*(if j then c else b)

def update (B C : Coeff) (m : Mode) (j : Bool) (k : ℝ) (w : State) (i : Coord) : ℝ :=
  if i.val < 6 then
    if m = .column then
      if i.val < 3 then B.column j (w 0) (w 1) (w 2) i.val
      else B.column j (w 3) (w 4) (w 5) (i.val-3) +
        C.column j (w 0) (w 1) (w 2) (i.val-3)
    else if i.val < 5 then B.matrix j 0 (w 0) (w 1) (w 2) (w 3) (w 4) i.val +
      C.matrix j k (w 6) (w 7) (w 8) (w 9) (w 10) i.val
    else 0
  else B.matrix j k (w 6) (w 7) (w 8) (w 9) (w 10) (i.val-6)

def jet (m : Mode) (j : Bool) (q h k : ℝ) (w : State) (i : Coord) : Jet :=
  ⟨w i, update (even q h) (dotEven q h) m j k w i,
    update (odd h) (dotOdd q h) m j k w i⟩

theorem circle (h e : ℝ) (he : e^2 = h*factor h) : rho h^2+e^2 = 1 := by
  rw [he]
  unfold factor rho
  ring

theorem injection_step (q h : ℝ) :
    h*injection q h = q^12*rho h^2*(1-rho h^4)/2 := by
  have hp : h*factor h = 1-rho h^2 := by unfold rho factor; ring
  unfold injection
  rw [show 1-rho h^4=(1-rho h^2)*(1+rho h^2) by ring,← hp]
  ring

end Rotation

end
end Landau.Sharp.TriMoment
