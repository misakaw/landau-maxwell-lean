module
public import Sharp.Residual28Estimate
public import Sharp.Beam28Flow
public import Sharp.Beam28Chord
public import Sharp.Drift28Axes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Line
open Delta Two
variable {k i j : Fin d} {x c v A Y Z B T : ℝ}

def cap (d : ℕ) (t : ℝ) :=
  Axial.cap (order d) (thermalFactor d t) (Axial.timeX t)

def base (d : ℕ) (t : ℝ) :=
  massB (order d) (Axial.timeX t)

def top (d : ℕ) (t x h : ℝ) :=
  (x*(2*base d t-order d*speed (order d) (thermalFactor d t))+h)/cap d t

def low (d : ℕ) (t x h : ℝ) :=
  (x*speed (order d) (thermalFactor d t)+h)/(1-thermalFactor d t)

def correction (d : ℕ) (t x : ℝ) :=
  x*speed (order d) (thermalFactor d t)/(order d+thermalFactor d t)

theorem gap_pos (hd : 2 ≤ d) (ht : 0 < t) :
    0 < 1-thermalFactor d t :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (relaxationRate_pos hd)) ht))

theorem project (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k) (t x h : ℝ) :
    α μ k t x h 0 = axis k (top d t x h) (low d t x h) := by
  funext i
  rw [α,hk.half hd hs,hk.var hs,zero_mul,add_zero]
  unfold axis
  split <;> rfl

theorem hotTarget (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k)
    (ht : 0 < t) (x c h v : ℝ) :
    heatTarget μ t x c h v k = c/2 + low d t x h + v/(2*(1-thermalFactor d t)) := by
  have hR := gap_pos hd ht
  rw [heatTarget,demand,hk.driftRate hd hs,hk.matrix_eq hd hs]
  simp only [axis,ite_true,low]
  field_simp
  ring

theorem coldTarget (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k)
    (hi : i ≠ k) (x c h v t : ℝ) :
    heatTarget μ t x c h v i = c/2 - correction d t x +
      order d * (v+2*h)/(2*(order d+thermalFactor d t)) := by
  have hq := order_pos hd
  have hR := thermalFactor_pos d t
  have hm : 0 < 1+thermalFactor d t/order d := by positivity
  rw [heatTarget,demand,hk.driftRate hd hs,hk.matrix_eq hd hs]
  simp only [axis,ite_eq_right hi,correction]
  field_simp
  ring

#print axioms project
#print axioms coldTarget

end Line

end Dual

end
end Landau.Sharp
