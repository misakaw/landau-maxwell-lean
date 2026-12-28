module
public import Sharp.Early28Finite
public import Sharp.Early28Chord
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

def y (x : ℝ) := 1-x
def R (x : ℝ) := (y x)^6
def z (x δ : ℝ) := (1-δ)*R x
def heat (x δ : ℝ) :=
  x*y x - (1-δ)/2*(y x)^2*(1-3*(y x)^4+2*(y x)^5)
def hRate (x δ : ℝ) := y x - z x δ*(1+5*x)-2*heat x δ

def BH (x δ : ℝ) := (y x)^4*(3-2*δ)
def BC (x δ : ℝ) := (y x)^4*δ
def VH (x δ : ℝ) := 1+2*z x δ-BH x δ
def VC (x δ : ℝ) := 1-z x δ-BC x δ
def AH (x δ : ℝ) := 2*x*(1-z x δ-VH x δ)+heat x δ
def AC (x δ : ℝ) := 2*x*(1+z x δ/2-VC x δ)+heat x δ

def unit (x : ℝ) := 1-(y x)^2
def width (x : ℝ) := (y x)^2*(1-(y x)^4)/2
def ang (x : ℝ) := 2*x*(y x)^5
def lower (x δ : ℝ) := unit x-width x+δ*width x
def higher (x : ℝ) := unit x+width x/2
def IH (x δ : ℝ) := (lower x δ+(width x-ang x)/2+ang x*(3-2*δ)/2)/(lower x δ*higher x)
def IC (x δ : ℝ) := (2*lower x δ+(width x-ang x)+ang x*δ)/(lower x δ*higher x)

/-- P and Q include the payments for the omitted angular direction.
Q is the sum of the two cold components. -/
def amount (x δ P Q W U : ℝ) :=
  (P-4*x^2*BH x δ-(AH x δ-W)^2/VH x δ)/W + (W-2*heat x δ)*IH x δ +
  ((Q-8*x^2*BC x δ-2*(AC x δ-U)^2/VC x δ)/U + (U-2*heat x δ)*IC x δ)

def weights (k : Fin 3) (W U : ℝ) := axis k (1/W) (1/U)
def invoice (μ₀ : Measure (Space 3)) (k : Fin 3) (t P Q : ℝ) : Space 3 :=
  fun i => axis k P (Q/2) i -
    Delta.floor μ₀ k t (Axial.timeX t) (heat (Axial.timeX t) (diffusivity μ₀ k)) 0 i

end Prompt

end Dual

end
end Landau.Sharp
