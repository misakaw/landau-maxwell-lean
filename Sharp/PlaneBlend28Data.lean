module
public import Sharp.PlaneTilt28Shift
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneBlend

open PlaneMix PlaneAxis PlaneBox PlaneHeat PlaneTilt
open Landau.Dynamics Landau.Velocity.Atom

variable {x y p : ℝ}


/-- Keep a fraction of the transverse label variation in the
score pairing, and the remainder in the signed entropy derivative. -/
def fraction (x : ℝ) := 1 - 9/2*x

def hotA (x : ℝ) := 26-70*x
def coldA (x : ℝ) := 2-9*x
def speed (p x : ℝ) := fraction x * (p/x)
def rateH (x y : ℝ) := amp x y*(31/20-x)+y*hotA x
def rateC (x y : ℝ) := amp x y*(11/2-27/4*x)+y*coldA x
def weightH (y : ℝ) := 5/2+14*y
def signTerm (p x y : ℝ) := x*weightH y/2-hotOffset p*y
def side (p x y : ℝ) : ℝ := if 0 ≤ signTerm p x y then 1 else 0

def first (p x y g : ℝ) := hotRoom p x y + fraction x*hotDebit p y +
  g*signTerm p x y*hotJ p x y + x*rateH x y/(2*weightH y)
def second (p x y : ℝ) := coldRoom p x y + fraction x*coldDebit p x y +
  x*((sideTariff x/2-coldOffset p x*y)*coldJ p x y + rateC x y/(2*sideTariff x))

def fee (x y g : ℝ) :=
  g*((3/8+3/4*x)*y + (27/8-27/5*x)*x^2) + (1-g)*(3/16*y+27/4*x^2)

def den (p x y : ℝ) := weightH y*divisor p x y

def num (p x y g : ℝ) :=
  2*weightH y*sideTariff x*chordD p x y*(1+p)*(1+p^2)*reserve p x y -
    fraction x*weightH y*sideTariff x*chordD p x y*(1+p)^2*(1+p^2)*coldWidth p x y*p^2*y -
    fraction x*weightH y*sideTariff x*chordD p x y*(1+p)*(1+p^2)*hotWidth p y*p^2*y*x^2 -
    g*weightH y*sideTariff x*(1+p^2)*coldWidth p x y*hotN p x y*
      (x*weightH y*(1+p)-2*y*hotDrift p) -
    x*weightH y*sideTariff x*hotWidth p y*coldN p x y*
      (sideTariff x*(1+p)*(1+p^2)-2*y*coldDrift p x) -
    sideTariff x*chordD p x y*(1+p)^2*(1+p^2)*hotWidth p y*coldWidth p x y*x*rateH x y -
    weightH y*chordD p x y*(1+p)^2*(1+p^2)*hotWidth p y*coldWidth p x y*x*rateC x y -
    den p x y*p*fraction x*fee x y g

theorem positive (hd : Sector p x y) :
    0 < fraction x ∧ 0 < weightH y ∧ 0 < sideTariff x ∧
    0 ≤ rateH x y ∧ 0 ≤ rateC x y := by
  have hx := hd.2.1
  have hy := hd.1.2.2.2.1
  have ha := hd.1.amp_range.1
  have hk : 0 ≤ hotA x := by unfold hotA;linarith
  have hr : 0 ≤ coldA x := by unfold coldA;linarith
  have hh : 0 < 31/20-x := by linarith
  have hc : 0 < 11/2-27/4*x := by linarith
  unfold rateH rateC fraction weightH sideTariff
  exact ⟨by linarith,by linarith,by linarith,by positivity,by positivity⟩

theorem balance (hd : Sector p x y) (g : ℝ) :
    (3*p-(first p x y g+second p x y+p*fraction x*fee x y g))*den p x y =
      num p x y g := by
  obtain ⟨hc,he,hD⟩ := hd.1.positive
  have hp := hd.1.p_range.1
  obtain ⟨_,hh,hk,_⟩ := positive hd
  unfold first second hotDebit coldDebit hotRoom coldRoom hotJ coldJ signTerm
    hotOffset coldOffset num reserve den divisor
  field_simp
  ring

#print axioms balance

end PlaneBlend

end
end Landau.Sharp
