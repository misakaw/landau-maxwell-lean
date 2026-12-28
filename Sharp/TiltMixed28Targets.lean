module
public import Sharp.TiltMixed28Combine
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
variable {p x y l : ℝ} {m : Test → ℝ}

structure Targets (p x y : ℝ) (m : Test → ℝ) : Prop where
  unit : m .unit = 1
  u2 : m .u2 ≤ 28/100
  v2 : m .v2 ≤ 501/1000
  g2 : m .g2 = secondK p
  g4 : m .g4 = fourthK p x
  q2 : m .q2 = p/2
  q4 : m .q4 = fourthG p x
  pair : 0 ≤ m .vq
  hot : m .hot = 1+p+p^2+y*p^3
  cold : m .cold = 1+amp x y*p^3
  hot2 : m .hot2 ≤ (floorH p y)^2 + 2*floorH p y + 3
  score : m .time ≤ 152/100

theorem Targets.variance (h : Targets p x y m) (hs : Strip p x y) :
    m .cold+(2-x*y)*m .g2+x^2*y*m .q2 = volumeC p x y := by
  rw [h.cold,h.g2,h.q2,hs.1]
  unfold volumeC secondK coldWidth amp
  ring

theorem Targets.projected (h : Targets p x y m) (hs : Strip p x y) :
    m .hot/chordD p x y-2*(1/volumeC p x y)*m .unit+
      (1/volumeC p x y)^2*(m .cold+(2-x*y)*m .g2+x^2*y*m .q2) ≤ 51/100 := by
  rw [h.variance hs,h.hot,h.unit]
  have h₁ := (signs hs).2.2.1
  rw [show (1/volumeC p x y)^2*volumeC p x y=1/volumeC p x y by
    rw [pow_two,mul_assoc,div_mul_cancel₀ _ h₁.ne',mul_one] ]
  linarith only [observedC hs]

theorem Targets.allowance (h : Targets p x y m) (hs : Strip p x y) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    combine p x y l b (1/volumeC p x y) m ≤ 2*rate x := by
  have hx := hs.2.1.1
  have hC := (signs hs).2.2.1
  have hr : 0 ≤ 2*l*(1/volumeC p x y)*b*x*m .vq :=
    mul_nonneg (by positivity) h.pair
  have hw : m .cold/chordD p x y ≤ 52/100 := h.cold.symm ▸ observedH hs
  have hk : m .hot2/(chordD p x y)^2 ≤ 1 :=
    (div_le_div_of_nonneg_right h.hot2 (sq_nonneg _)).trans (precisionC hs)
  have ht : m .q4+m .q4/2+5*(m .hot2/(chordD p x y)^2) ≤ 4*(5/3:ℝ)^2 := by
    rw [h.q4]
    linarith only [fluctuationC hs,hk]
  have hh : 1/4*m .g4+m .g2/floorH p y+3*m .unit/(floorH p y)^2 ≤ 2 := by
    simpa only [h.g4,h.g2,h.unit,mul_one] using fluctuationH hs
  have hcost := cap (y:=1) hx zero_le_one
  simp only [meanCost,one_mul,mul_one] at hcost
  unfold combine
  linarith only [hr,h.u2,h.v2,h.projected hs,hw,hh,hcost,
    mul_le_mul_of_nonneg_left ht hx,
    mul_le_mul_of_nonneg_left h.score (show 0 ≤ 13/16+4/3*x by positivity)]

#print axioms Targets.allowance

end TiltMixed

end
end Landau.Sharp
