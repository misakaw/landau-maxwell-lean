module
public import Sharp.ShadowLaw29Affine
public import Sharp.TangentGap28
public import Sharp.Poly28Base
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}

def dilation (q : ℕ) := hotScale q / Tangent.height q

def factor (q : ℕ) (a : ℝ) := coldScale q / Real.sqrt (Tangent.width q a)

def curvature (q : ℕ) (a : ℝ) := a/(q*Tangent.width q a)*(coldScale q^2/2)

def transverse (k : Fin (q+1)) (a : ℝ) (x y : Space (q+1)) :=
  factor q a • (side k y - side k x)

def axial (k : Fin (q+1)) (a : ℝ) (x y : Space (q+1)) :=
  (Tangent.height q)⁻¹*(hotScale q*y k - a +
    curvature q a * (r2 (side k y)-r2 (side k x)))

theorem dilation_pos (hq : 0 < q) : 0 < dilation q :=
  div_pos (hotScale_pos hq) (Tangent.height_pos hq)

theorem factor_pos (hq : 0 < q) (a : ℝ) : 0 < factor q a :=
  div_pos (coldScale_pos hq) (Real.sqrt_pos.mpr (Tangent.width_pos hq _))

theorem dilation_sq (hq : 0 < q) : dilation q ^ 2 = 2*q := by
  have hb := Tangent.base_pos hq
  rw [dilation,div_pow,hotScale,mul_pow,Real.sq_sqrt hb.le,Tangent.height_sq hq]
  field_simp

theorem factor_sq (hq : 0 < q) (a : ℝ) :
    factor q a ^ 2 = 2*Tangent.base q / Tangent.width q a := by
  rw [factor,div_pow,coldScale,Real.sq_sqrt (by have := Tangent.base_pos hq; positivity),
    Real.sq_sqrt (Tangent.width_pos hq _).le]

theorem axial_poly (k : Fin (q+1)) (a : ℝ) (x : Space (q+1)) :
    Poly 2 (axial k a x) := by
  have hr : Poly 2 (fun y => r2 (side k y)) :=
    Poly.sum (F:=fun j y => (side k y j)^2) Finset.univ fun j _ => (Poly.variable (k.succAbove j)).pow 2
  exact Poly.smul _ ((((Poly.variable k).smul (hotScale q)).step.sub (.const 2 a)).add
    ((hr.sub (.const 2 (r2 (side k x)))).smul (curvature q a)))

theorem moves (hq : 0 < q) (k : Fin (q+1)) (v x y : Space (q+1)) (t : ℝ) :
    unscale k v x 1 (y+(hotScale q*t) • e k) = unscale k v x 1 y + t • e k := by
  funext i
  by_cases hi : i = k
  · subst i
    have hh := hotScale_pos hq
    simp only [unscale,e,↓reduceIte,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  simp [unscale,hi,e,Ne.symm hi]

#print axioms dilation_sq
#print axioms axial_poly
#print axioms moves

end ScoreChart
end
end Landau.Sharp
