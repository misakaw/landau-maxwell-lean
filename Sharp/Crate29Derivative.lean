module
public import Sharp.Crate29Weight
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Splice (ID Edge Letter letter applyRow)
open Sill (Data)
open Digits
variable {x y r j S : ℝ} {d : Data}

def Curve.slope (p : Curve) (x y : ℝ) :=
  p.unit.val*(value x p.b+2*y*value x p.g+3*y^2*value x p.h)

theorem Curve.derivative (p : Curve) (x y : ℝ) :
    HasDerivAt (p.val x) (p.slope x y) y := by
  have h := hasDerivAt_id' y
  have h₃ := (hasDerivAt_const y (value x p.g)).add (h.mul_const (value x p.h))
  have h₂ := (hasDerivAt_const y (value x p.b)).add (h.mul h₃)
  have h₁ := (hasDerivAt_const y (value x p.a)).add (h.mul h₂)
  convert h₁.const_mul p.unit.val using 1
  · rfl
  simp only [slope,Pi.add_apply,Pi.mul_apply]
  ring

theorem Curve.euler (p : Curve) (x y : ℝ) (k : ℕ) :
    p.jet x y k = (k:ℝ)*p.val x y + y*p.slope x y := by
  simp only [jet,val,slope,Nat.cast_add,Nat.cast_one]
  push_cast
  ring

theorem Record.continuous (s : Record) (x j S : ℝ) :
    Continuous (s.trial x j S) := by
  have hh : Continuous (s.graph.val x) :=
    continuous_iff_continuousAt.mpr fun y => (s.graph.derivative x y).continuousAt
  exact (continuous_const.mul (continuous_id.pow s.time)).mul
    (hh.comp (continuous_const.mul continuous_id))

theorem Record.derivative (s : Record) (x j S : ℝ) (hr : 0 < r) :
    HasDerivAt (s.trial x j S) (s.rate x j S r/r) r := by
  have he : r*r^(s.time-1)*(s.time:ℝ) = r^s.time*(s.time:ℝ) := by
    by_cases h : s.time = 0
    · simp [h]
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have h := hasDerivAt_id' r
  have hy := (s.graph.derivative x (S*r)).comp r (h.const_mul S)
  have hm := ((h.pow s.time).const_mul (j^s.dist)).mul hy
  convert hm using 1
  · rfl
  apply (div_eq_iff hr.ne').mpr
  simp only [rate,Curve.euler,Function.comp_apply,Pi.pow_apply]
  linear_combination -(j^s.dist*s.graph.val x (S*r))*he

#print axioms Record.derivative

end Crate
end
end Landau.Sharp
