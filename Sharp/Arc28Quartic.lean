module
public import Sharp.Arc28PowerCov
public import Sharp.Arc28PowerAx
public import Sharp.Arc28PowerLat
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


open PlaneHeat

def d0 (q : ℝ) := (loss q)^2-(radius q)^2
def d1 (q : ℝ) := 2*loss q*(radius q)^2
def d2 (q : ℝ) := -(loss q)^2*(radius q)^2
def rateFactor (q : ℝ) := 152/100*(loss q)^2*(omega q)^2
def b0 (q : ℝ) := d0 q*rateFactor q - 2*value q axPower0/18480
def b1 (q : ℝ) := d1 q*rateFactor q - (2*value q axPower1+loss q*value q latPower0)/18480
def b2 (q : ℝ) := d2 q*rateFactor q - loss q*value q latPower1/18480

def diff0 (q : ℝ) := d0 q*b0 q-
  (component0 q+component1 q+component2 q+component3 q+component4 q)
def diff1 (q : ℝ) := d0 q*b1 q+d1 q*b0 q+
  loss q*(component1 q+2*component2 q+3*component3 q+4*component4 q)
def diff2 (q : ℝ) := d0 q*b2 q+d1 q*b1 q+d2 q*b0 q-
  (loss q)^2*(component2 q+3*component3 q+6*component4 q)
def diff3 (q : ℝ) := d1 q*b2 q+d2 q*b1 q+(loss q)^3*(component3 q+4*component4 q)
def diff4 (q : ℝ) := d2 q*b2 q-(loss q)^4*component4 q

theorem factor_det (q y : ℝ) : lowerDet q y = d0 q + y*d1 q + y^2*d2 q := by
  unfold lowerDet amp d0 d1 d2
  ring

theorem factor_budget (q y : ℝ) :
    152/100*timeDen q y-projected q y (solution q) =
    lowerDet q y*(b0 q+y*b1 q+y^2*b2 q) - covPower q y := by
  rw [projected,axPower_id,latPower_id,covPower_id]
  unfold timeDen b0 b1 b2 rateFactor axPower latPower
  rw [factor_det]
  ring

theorem factor_time (q y : ℝ) :
    152/100*timeDen q y-projected q y (solution q) =
      quartic y (diff0 q) (diff1 q) (diff2 q) (diff3 q) (diff4 q) := by
  rw [factor_budget,factor_det]
  unfold diff0 diff1 diff2 diff3 diff4 covPower quartic amp
  ring

theorem quartic_nonneg {a b c d e : ℝ} (hy : y ∈ Icc (0:ℝ) (3/5))
    (h0 : 0 ≤ a) (h1 : 0 ≤ 4*a+3/5*b) (h2 : 0 ≤ 6*a+9/5*b+9/25*c)
    (h3 : 0 ≤ 4*a+9/5*b+18/25*c+27/125*d)
    (h4 : 0 ≤ a+3/5*b+9/25*c+27/125*d+81/625*e) :
    0 ≤ quartic y a b c d e := by
  let t := 5/3*y
  have hl : 0 ≤ t := by unfold t; linarith only [hy.1]
  have hu : 0 ≤ 1-t := by unfold t;linarith only [hy.2]
  have hi : quartic y a b c d e =
      a*(1-t)^4+(4*a+3/5*b)*t*(1-t)^3+(6*a+9/5*b+9/25*c)*t^2*(1-t)^2+
      (4*a+9/5*b+18/25*c+27/125*d)*t^3*(1-t)+
      (a+3/5*b+9/25*c+27/125*d+81/625*e)*t^4 := by
    unfold t quartic
    ring
  rw [hi]
  positivity

#print axioms factor_time
#print axioms quartic_nonneg

end Arc

end
end Landau.Sharp
