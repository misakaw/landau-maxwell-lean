module
public import Sharp.TiltMixed28Parameters
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


open PlaneBox PlaneHeat

variable {x y p : ℝ}

theorem signs (hs : Strip p x y) :
    0 < p ∧ 0 < floorH p y ∧ 0 < volumeC p x y ∧ 0 < chordD p x y := by
  obtain ⟨rfl,⟨hx,hx'⟩,hy,hy'⟩ := hs
  have hp : 0 < 1-x := by linarith only [hx']
  have ha : 0 < amp x y := by
    unfold amp
    linarith only [mul_le_mul hx' hy' hy (by norm_num)]
  unfold volumeC coldWidth chordD floorH band
  exact ⟨hp,by positivity,by positivity,by positivity⟩

theorem observedH (hs : Strip p x y) :
    (1+amp x y*p^3)/chordD p x y ≤ 52/100 :=
  (div_le_iff₀ (signs hs).2.2.2).mpr (sub_nonneg.mp (validH hs))

theorem observedC (hs : Strip p x y) :
    (1+p+p^2+y*p^3)/chordD p x y - 1/volumeC p x y ≤ 51/100 := by
  obtain ⟨_,_,hC,hD⟩ := signs hs
  rw [sub_le_iff_le_add,div_le_iff₀ hD]
  apply le_of_mul_le_mul_right _ hC
  rw [mul_right_comm (51/100 + 1/volumeC p x y),add_mul (51/100 : ℝ),div_mul_cancel₀ _ hC.ne']
  linarith only [validC hs]

theorem precisionC (hs : Strip p x y) :
    ((floorH p y)^2+2*floorH p y+3)/(chordD p x y)^2 ≤ 1 :=
  (div_le_one (pow_pos (signs hs).2.2.2 2)).mpr (sub_nonneg.mp (validK hs))

theorem fluctuationH (hs : Strip p x y) :
    1/4*fourthK p x + secondK p / floorH p y + 3/(floorH p y)^2 ≤ 2 := by
  have h := (signs hs).2.1
  field_simp
  linarith only [validR hs]

theorem fluctuationC (hs : Strip p x y) :
    fourthG p x + (fourthG p x/2+2) + 3 ≤ 4*(5/3:ℝ)^2 := by
  linarith only [validG hs]

theorem projection_sign (hs : Strip p x y) :
    0 ≤ x*p/2 - x^2/4 + 3*x^2*p/8 := by
  obtain ⟨rfl,⟨hx,hx'⟩,_⟩ := hs
  have h : 0 ≤ 1-x := by linarith
  nlinarith only [mul_nonneg hx (show 0 ≤ 2-3*x by linarith),
    mul_nonneg (sq_nonneg x) h]

#print axioms observedC
#print axioms fluctuationH

end TiltMixed

end
end Landau.Sharp
