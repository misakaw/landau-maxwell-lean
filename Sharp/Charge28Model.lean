module
public import Sharp.Prompt28Data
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

def linear (x : ℝ) := y x-6*x
def source (x δ : ℝ) := (1+5*x)*(1-z x δ)
def den (x : ℝ) := (2+R x)*(10+3*R x)
def invNum (x δ : ℝ) := 4*(10+3*R x)+20*δ*R x
def taxH (x δ : ℝ) :=
  5/2*(y x)^2*(1-z x δ)+30*y x*x*z x δ-2*y x*heat x δ
def taxCNum (x δ : ℝ) :=
  den x*((2+z x δ)/2*(linear x)^2+2*linear x*source x δ+
    (y x)^2/2*(1+2*z x δ)-30*y x*x*z x δ-4*y x*heat x δ) +
    (source x δ)^2*invNum x δ/2
def taxC (x δ : ℝ) := taxCNum x δ/den x

def charge (μ₀ : Measure (Space 3)) (k : Fin 3) (t : ℝ) :=
  let x := Axial.timeX t
  let δ := diffusivity μ₀ k
  tax μ₀ k t x (y x) (heat x δ) (hRate x δ) 0

theorem den_pos (x : ℝ) : 0 < den x := by
  unfold den R
  positivity

end Prompt

end Dual

end
end Landau.Sharp
