module
public import Sharp.Arc28Range
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open PlaneBox PlaneHeat TiltMixed

def Sym.ph (P : Sym) (x : ℝ) := x^2*P.c/P.det
def Sym.pc (P : Sym) (x : ℝ) := x*P.a/P.det
def Sym.upper (P : Sym) (x : ℝ) := P.c/x
def Sym.left (P : Sym) (x : ℝ) := P.a/x^2

variable {w : State}

theorem bounded.precisions (hw : bounded q w) (h : Range q y) :
    let P := covariance q y w
    let x := loss q
    0 ≤ P.ph x ∧
    P.ph x ≤ P.upper x/chordD (q^2) x y ∧
    P.ph x ≤ 1/floorH (q^2) y ∧
    0 ≤ P.pc x ∧
    P.pc x ≤ P.left x/chordD (q^2) x y := by
  let P := covariance q y w
  let x := loss q
  have hx : 0 < x := h.x_pos
  have hp := (signs h.strip).2.1
  have hc := (signs h.strip).2.2.2
  have hd : x^3*chordD (q^2) x y ≤ P.det := by
    rw [show x=loss q by rfl,← lower_det]
    exact hw.determinant _
  have hl : 0 < P.det := h.det_pos.trans_le (hw.determinant _)
  obtain ⟨ha,hb,hu⟩ := hw.diagonal h
  change 0 < P.a at ha
  change 0 < P.c at hb
  have h₁ : P.ph x ≤ P.upper x/chordD (q^2) x y := by
    apply (div_le_div_of_nonneg_left (show 0 ≤ x^2*P.c by positivity)
      (show 0 < x^3*chordD (q^2) x y by positivity) hd).trans_eq
    unfold Sym.upper
    field_simp
  have h₂ : P.upper x/chordD (q^2) x y ≤ 1/floorH (q^2) y := by
    rw [div_le_div_iff₀ hc hp,Sym.upper,one_mul,div_mul_eq_mul_div,div_le_iff₀ hx]
    change P.c*floorH (q^2) y ≤ floorH (q^2) y*(1+amp x y*band (q^2))*x
    exact (mul_le_mul_of_nonneg_right hu hp.le).trans_eq (by dsimp [x];ring)
  refine ⟨div_nonneg (by positivity) hl.le,h₁,h₁.trans h₂,div_nonneg (by positivity) hl.le,?_⟩
  change P.pc x ≤ P.left x / chordD (q^2) x y
  apply (div_le_div_of_nonneg_left (show 0 ≤ x*P.a by positivity)
      (show 0 < x^3*chordD (q^2) x y by positivity) hd).trans_eq
  unfold Sym.left
  field_simp

#print axioms bounded.precisions

end Arc

end
end Landau.Sharp
