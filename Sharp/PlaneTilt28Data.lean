module
public import Sharp.PlaneProof28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


/-- Remaining triangular region. The quantities below are evaluated after
rescaling time by x=1-exp(-2t) and the least diffusion by y=δ/x. -/
def Sector (p x y : ℝ) : Prop :=
  Domain p x y ∧ x < 3/25 ∧ 4*x+y < 3/5

def allowance (p x y : ℝ) :=
  y/((1+p)*hotWidth p y) + x*(21/100-x/4)
def pivot (p x y : ℝ) := 5/4*x-hotOffset p*y
def hotDebit (p y : ℝ) := p^2*y/(2*hotWidth p y)
def coldDebit (p x y : ℝ) := p^2*y*x^2/(2*(1+p)*coldWidth p x y)
def hotRate (x y : ℝ) := amp x y*(31/20-x)+y
def coldRate (x y : ℝ) := amp x y*(11/2-27/4*x)+2*y

def warm (p x y g : ℝ) := hotRoom p x y + hotDebit p y + g*pivot p x y*hotJ p x y +
  x*hotRate x y/5
def cool (p x y : ℝ) := coldRoom p x y + coldDebit p x y +
  x*((sideTariff x/2-coldOffset p x*y)*coldJ p x y + coldRate x y/(2*sideTariff x))

def divisor (p x y : ℝ) :=
  2*sideTariff x*chordD p x y*(1+p)^2*(1+p^2)*hotWidth p y*coldWidth p x y

def balance (p x y g : ℝ) :=
  2*sideTariff x*chordD p x y*(1+p)*(1+p^2)*reserve p x y -
    sideTariff x*chordD p x y*(1+p)^2*(1+p^2)*coldWidth p x y*p^2*y -
    sideTariff x*chordD p x y*(1+p)*(1+p^2)*hotWidth p y*p^2*y*x^2 -
    g*sideTariff x*(1+p^2)*coldWidth p x y*hotN p x y*(5/2*x*(1+p)-2*y*hotDrift p) -
    x*sideTariff x*hotWidth p y*coldN p x y*(sideTariff x*(1+p)*(1+p^2)-2*y*coldDrift p x) -
    2/5*sideTariff x*chordD p x y*(1+p)^2*(1+p^2)*hotWidth p y*coldWidth p x y*x*hotRate x y -
    chordD p x y*(1+p)^2*(1+p^2)*hotWidth p y*coldWidth p x y*x*coldRate x y -
    divisor p x y*p*(21/100*x-1/4*x^2) -
    2*sideTariff x*chordD p x y*(1+p)*(1+p^2)*coldWidth p x y*p*y

theorem divisor_pos (hd : Domain p x y) : 0 < divisor p x y := by
  obtain ⟨hc,he,hD⟩ := hd.positive
  have hp := hd.p_range.1
  have hk : 0 < sideTariff x := by unfold sideTariff;linarith only [hd.2.1]
  unfold divisor
  positivity

theorem balance_eq (hd : Domain p x y) (g : ℝ) :
    (3*p-(warm p x y g+cool p x y+p*allowance p x y))*divisor p x y = balance p x y g := by
  obtain ⟨hc,he,hD⟩ := hd.positive
  have hp := hd.p_range.1
  have hk : 0 < sideTariff x := by unfold sideTariff;linarith only [hd.2.1]
  unfold warm cool hotDebit coldDebit hotRoom coldRoom hotJ coldJ pivot
    allowance hotOffset coldOffset balance reserve divisor
  field_simp
  ring

#print axioms balance_eq

end PlaneTilt

end
end Landau.Sharp
