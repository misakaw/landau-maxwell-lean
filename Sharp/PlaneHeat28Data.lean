module
public import Sharp.PlaneBox28Strip
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneHeat

open PlaneMix PlaneAxis PlaneBox

variable {x y p h₁ h₂ : ℝ}


/-- The variables are x = 1-exp(-2t), p = 1-x and y = δ/x. -/
def Domain (p x y : ℝ) : Prop :=
  0 < x ∧ x ≤ 9/25 ∧ p = 1-x ∧ 0 ≤ y ∧ x*y ≤ 1

def amp (x y : ℝ) := 1-x*y
def hotWidth (p y : ℝ) := 1+p+y*p^2
def coldWidth (p x y : ℝ) := 1+amp x y*p^2
def chordD (p x y : ℝ) := ((3+2*p+p^2)/3+y*band p)*(1+amp x y*band p)
def hotN (p x y : ℝ) := (1+amp x y*p^3)*(1+p)*hotWidth p y-chordD p x y
def coldN (p x y : ℝ) := (1+p+p^2+y*p^3)*(1+p)*coldWidth p x y-chordD p x y

def hotDrift (p : ℝ) := p*(3*p-1)
def coldDrift (p x : ℝ) := -p*x*(3*p^2+2*p+1)
def hotOffset (p : ℝ) := hotDrift p/(1+p)
def coldOffset (p x : ℝ) := coldDrift p x/((1+p)*(1+p^2))

def hotV (p x y : ℝ) :=
  (amp x y*x^2*(31/20-x)+y*p*x/2)*(1+p)^2 + y*p*(1-p+2*p^2)^2
def coldV (p x y : ℝ) :=
  (amp x y*(11/2-27/4*x)+y*p/2)*(1+p)^2*(1+p^2)^2 + y*p*x*(1-p^2-2*p^3)^2

def hotRoom (p x y : ℝ) := 2*p^2/(1+p)+2*amp x y*p^2/hotWidth p y
def coldRoom (p x y : ℝ) := 2*p^2/(1+p)-2*x*amp x y*p^2/coldWidth p x y
def hotJ (p x y : ℝ) := hotN p x y / (chordD p x y*(1+p)*hotWidth p y)
def coldJ (p x y : ℝ) := coldN p x y / (chordD p x y*(1+p)*coldWidth p x y)
def hotR (p x y : ℝ) := hotV p x y/(1+p)^2
def coldR (p x y : ℝ) := coldV p x y/((1+p)^2*(1+p^2)^2)

def hotCharge (p x y h₁ : ℝ) :=
  hotRoom p x y + (h₁/2-hotOffset p*y)*hotJ p x y + hotR p x y/(2*h₁)
def coldCharge (p x y h₂ : ℝ) :=
  coldRoom p x y + x*((h₂/2-coldOffset p x*y)*coldJ p x y + coldR p x y/(2*h₂))

def tariff (x y : ℝ) := 1/4+3/2*x+5/2*y
def edgeTariff (x : ℝ) := 10/3*x
def sideTariff (x : ℝ) := 10/3-5/2*x

def reserve (p x y : ℝ) :=
  (3*p*(1+p)-4*p^2)*hotWidth p y*coldWidth p x y -
    2*amp x y*p^2*(1+p)*(coldWidth p x y-x*hotWidth p y)

def numerator (p x y h₁ h₂ : ℝ) :=
  2*h₁*h₂*chordD p x y*(1+p)*(1+p^2)^2*reserve p x y -
    h₁*h₂*(1+p^2)^2*(h₁*(1+p)-2*y*hotDrift p)*coldWidth p x y*hotN p x y -
    h₁*h₂*x*(1+p^2)*(h₂*(1+p)*(1+p^2)-2*y*coldDrift p x)*hotWidth p y*coldN p x y -
    h₂*chordD p x y*(1+p^2)^2*hotWidth p y*coldWidth p x y*hotV p x y -
    h₁*x*chordD p x y*hotWidth p y*coldWidth p x y*coldV p x y

def denominator (p x y h₁ h₂ : ℝ) :=
  2*h₁*h₂*chordD p x y*(1+p)^2*(1+p^2)^2*hotWidth p y*coldWidth p x y

theorem Domain.p_range (hd : Domain p x y) : 0 < p ∧ p < 1 := by
  rcases hd with ⟨hx,hu,rfl,_,_⟩
  constructor <;> linarith

theorem Domain.amp_range (hd : Domain p x y) : 0 ≤ amp x y ∧ amp x y ≤ 1 := by
  rcases hd with ⟨hx,_,_,hy,hδ⟩
  exact ⟨sub_nonneg.mpr hδ,sub_le_self _ (by positivity)⟩

theorem Domain.positive (hd : Domain p x y) :
    0 < hotWidth p y ∧ 0 < coldWidth p x y ∧ 0 < chordD p x y := by
  have hp := hd.p_range.1
  have hy := hd.2.2.2.1
  have ha := hd.amp_range.1
  unfold hotWidth coldWidth chordD band
  exact ⟨by positivity,by positivity,by positivity⟩

#print axioms Domain.positive

end PlaneHeat

end
end Landau.Sharp
