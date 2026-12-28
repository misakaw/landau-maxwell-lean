module
public import Sharp.Boost28Data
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

/-- The gauge correction uses the fraction 15δ of the available diffusivity. -/
def bump (x δ : ℝ) := 30*δ*(x*y x-(1-δ)*((y x)^2-(y x)^7)/5)
def heat (x δ : ℝ) := Prompt.heat x δ + bump x δ
def hRate (x δ : ℝ) := y x-z x δ*(1+5*x)+30*δ*y x*(1-z x δ)-2*heat x δ

def AH (x δ : ℝ) := 2*x*(1-z x δ-VH x δ)+heat x δ
def AC (x δ : ℝ) := 2*x*(1+z x δ/2-VC x δ)+heat x δ

def source (x δ : ℝ) := (1+5*x+30*δ*y x)*(1-z x δ)
def taxH (x δ : ℝ) :=
  (5/2+60*δ+450*δ^2)*(y x)^2*(1-z x δ)+30*y x*x*z x δ-2*y x*heat x δ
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

def axH (x δ κ : ℝ) := AH x δ+2*κ*δ*bh x
def axC (x δ κ : ℝ) := AC x δ+κ*(δ*bc x-BC x δ)
def addH (x δ κ : ℝ) := 2*κ^2*δ*bh x+2*κ*x*δ*(bc x-4*bh x)
def addC (x δ κ : ℝ) := 2*κ^2*δ*bc x+2*κ*x*δ*(2*bh x-3*bc x)

def amount (x δ κ P Q W U : ℝ) :=
  (P-4*x^2*BH x δ-(axH x δ κ-W)^2/VH x δ)/W + (W-2*heat x δ)*IH x δ +
  ((Q-2*(κ-2*x)^2*BC x δ-2*(axC x δ κ-U)^2/VC x δ)/U + (U-2*heat x δ)*IC x δ)

def invoice (μ₀ : Measure (Space 3)) (k : Fin 3) (t κ P Q : ℝ) : Space 3 :=
  fun i => axis k P (Q/2) i -
    Delta.floor μ₀ k t (Axial.timeX t) (heat (Axial.timeX t) (diffusivity μ₀ k)) κ i

end Prompt.Pivot

end Dual

end
end Landau.Sharp
