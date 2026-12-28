module
public import Sharp.Charge28Result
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

namespace Prompt.Boost
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

/-- Add an integrated fraction of the least diffusivity to the
clock correction. -/
def bump (x δ : ℝ) := (x*y x-(1-δ)*((y x)^2-(y x)^7)/5)/5
def heat (x δ : ℝ) := Prompt.heat x δ + bump x δ
def hRate (x δ : ℝ) := y x-z x δ*(1+5*x)+y x*(1-z x δ)/5-2*heat x δ

def AH (x δ : ℝ) := 2*x*(1-z x δ-VH x δ)+heat x δ
def AC (x δ : ℝ) := 2*x*(1+z x δ/2-VC x δ)+heat x δ

def amount (x δ P Q W U : ℝ) :=
  (P-4*x^2*BH x δ-(AH x δ-W)^2/VH x δ)/W + (W-2*heat x δ)*IH x δ +
  ((Q-8*x^2*BC x δ-2*(AC x δ-U)^2/VC x δ)/U + (U-2*heat x δ)*IC x δ)
def invoice (μ₀ : Measure (Space 3)) (k : Fin 3) (t P Q : ℝ) : Space 3 :=
  fun i => axis k P (Q/2) i -
    Delta.floor μ₀ k t (Axial.timeX t) (heat (Axial.timeX t) (diffusivity μ₀ k)) 0 i

def source (x δ : ℝ) := (1+5*x+y x/5)*(1-z x δ)
def taxH (x δ : ℝ) :=
  73/25*(y x)^2*(1-z x δ)+30*y x*x*z x δ-2*y x*heat x δ
def taxCNum (x δ : ℝ) :=
  den x*((2+z x δ)/2*(linear x)^2+2*linear x*source x δ+
    (y x)^2/2*(1+2*z x δ)-30*y x*x*z x δ-4*y x*heat x δ) +
    (source x δ)^2*invNum x δ/2
def taxC (x δ : ℝ) := taxCNum x δ/den x

def charge (μ₀ : Measure (Space 3)) (k : Fin 3) (t : ℝ) :=
  let x := Axial.timeX t
  let δ := diffusivity μ₀ k
  tax μ₀ k t x (y x) (heat x δ) (hRate x δ) 0

def TaxBound (μ₀ : Measure (Space 3)) (k : Fin 3) (t : ℝ) : Prop :=
  ∀ i j, i ≠ k → j ≠ k → i ≠ j →
    charge μ₀ k t k = taxH (Axial.timeX t) (diffusivity μ₀ k) ∧
    charge μ₀ k t i+charge μ₀ k t j ≤ taxC (Axial.timeX t) (diffusivity μ₀ k)

end Prompt.Boost

end Dual

end
end Landau.Sharp
