module
public import Sharp.Crate29Caps
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

open Digits

abbrev Row := List ℤ

def value (x : ℝ) : Row → ℝ
  | [] => 0
  | k::r => (k:ℝ)+x*value x r
def line (c : Config) : Row → Poly
  | [] => 0
  | k::r => Poly.numZ k + Poly.X c * line c r

theorem fit_line (c : Config) (x y : ℝ) (r : Row) :
    Poly.Holds c x y (line c r) (value x r) := by
  induction r with
  | nil => exact Poly.holds_zero c x y
  | cons k r ih =>
    exact (Poly.holds_numZ c x y k).add ((Poly.holds_X c x y).mul ih)

/-- Degree three in normalized intrinsic time. Each row has its own
polynomial in the centered dimension variable. -/
structure Curve where
  den : ℕ
  a : Row
  b : Row
  g : Row
  h : Row

namespace Curve

def unit (p : Curve) := Quota.frac 1 p.den

def val (p : Curve) (x y : ℝ) : ℝ :=
  p.unit.val*(value x p.a + y*(value x p.b + y*(value x p.g + y*value x p.h)))

def jet (p : Curve) (x y : ℝ) (k : ℕ) : ℝ :=
  p.unit.val*((k:ℝ)*value x p.a + y*((k+1:ℕ)*value x p.b +
    y*((k+2:ℕ)*value x p.g + y*((k+3:ℕ)*value x p.h))))

def start (p : Curve) (x : ℝ) := p.unit.val * value x p.a

def code (p : Curve) (c : Config) :=
  let Y := Poly.Y c
  Poly.scale p.unit (line c p.a + Y*(line c p.b + Y*(line c p.g + Y*line c p.h)))

def tangent (p : Curve) (c : Config) (k : ℕ) :=
  let Y := Poly.Y c
  Poly.scale p.unit (Poly.num k*line c p.a + Y*(Poly.num (k+1)*line c p.b +
    Y*(Poly.num (k+2)*line c p.g + Y*(Poly.num (k+3)*line c p.h))))

def origin (p : Curve) (c : Config) := Poly.scale p.unit (line c p.a)

variable (p : Curve) (c : Config) (x y : ℝ)

theorem fit : Poly.Holds c x y (p.code c) (p.val x y) := by
  have h := Poly.holds_Y c x y
  have h₃ := (fit_line c x y p.g).add (h.mul (fit_line c x y p.h))
  have h₂ := (fit_line c x y p.b).add (h.mul h₃)
  exact ((fit_line c x y p.a).add (h.mul h₂)).scale p.unit

theorem fit_jet (k : ℕ) :
    Poly.Holds c x y (p.tangent c k) (p.jet x y k) := by
  have h := Poly.holds_Y c x y
  have t (n : ℕ) (r : Row) := (Poly.holds_num c x y n).mul (fit_line c x y r)
  have h₃ := (t (k+2) p.g).add (h.mul (t (k+3) p.h))
  have h₂ := (t (k+1) p.b).add (h.mul h₃)
  exact ((t k p.a).add (h.mul h₂)).scale p.unit

theorem fit_start : Poly.Holds c x y (p.origin c) (p.start x) :=
  (fit_line c x y p.a).scale p.unit

theorem at_zero : p.val x 0 = p.start x := by simp [val,start]

#print axioms fit_jet
end Curve

end Crate
end
end Landau.Sharp
