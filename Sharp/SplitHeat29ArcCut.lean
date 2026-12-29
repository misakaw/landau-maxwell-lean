module
public import Sharp.SplitHeat29ArcGap
public import Sharp.SplitHeat29ArcClocks
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
open Chord
open Landau.Sharp.Digits.Vector
variable {δ : ℝ}

theorem numeric (hs : s < 1) (hj : 0 < j)
    (hv : 0 ≤ Tight.value s j z c k h) :
    let u := 1-s
    let p := key s j z/box s
    let R := u^2*p^2
    let D := (u-R)/(1+2*j)
    let M := u^2*p*(loc s z/box s)
    0 ≤ gap (1+j) j s u p R k h (s-c*D) (s+j*D) (s+(j-c)*D+c*M) := by
  dsimp only
  let u := 1-s
  let x := box s
  let a := loc s z
  let p := key s j z
  let r := u^2*p^2
  let b := u*x^2-r
  let m := u^2*p*a
  let e := (1+2*j)*x^2
  have hx : 0 < x := box_pos hs
  have he : 0 < e := by unfold e; positivity
  have hn : 0 < 1+2*j := by positivity
  have hl : 0 ≤ test (1+j) j s u x p r k h (s*e-c*b)
      (s*e+j*b) (s*e+(j-c)*b+c*(1+2*j)*m) := hv
  have hh := gap_scale (e:=e) rfl hx hj hl
  have he1 : (s*e-c*b)/e = s-c*(b/e) := by field_simp
  have he2 : (s*e+j*b)/e = s+j*(b/e) := by field_simp
  have he3 : (s*e+(j-c)*b+c*(1+2*j)*m)/e =
      s+(j-c)*(b/e)+c*(u^2*(p/x)*(a/x)) := by
    unfold m e
    field_simp
  have he4 : b/e = (u-u^2*(p/x)^2)/(1+2*j) := by
    unfold b e r
    field_simp
  rw [he1,he2,he3,he4,show r/x^2 = u^2*(p/x)^2 by unfold r;ring] at hh
  exact hh

#print axioms numeric

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
