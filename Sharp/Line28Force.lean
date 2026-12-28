module
public import Sharp.Line28Spin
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

def hot (d : ℕ) (t x c h v : ℝ) :=
  Delta.Axes.F (thermalFactor d t) c (top d t x h) (low d t x h) v

def cold (d : ℕ) (t x c h v : ℝ) :=
  Delta.Axes.G (order d) (thermalFactor d t) x c (base d t) (top d t x h) (low d t x h)
    (correction d t x) h v

theorem forcing_line (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k) (ht : 0 < t)
    (x c h v : ℝ) :
    Delta.forcing μ k t x c h v 0 = axis k (hot d t x c h v) (cold d t x c h v) := by
  funext i
  rw [Delta.forcing_eq hd hs ht,noGap hd hs hk ht,add_zero,Delta.heatCost,
    project hd hs hk,hk.matrix_eq hd hs]
  by_cases he : i = k
  · subst i
    rw [topSpin hd hs hk,hotTarget hd hs hk ht]
    simp only [axis,ite_true,hot,Delta.Axes.F]
    ring
  rw [lowSpin hd hs hk he,coldTarget hd hs hk he]
  simp only [axis,ite_eq_right he,cold,Delta.Axes.G]
  have hq := order_pos hd
  rw [show cap d t = 1+order d*thermalFactor d t-base d t by rfl,
    show 1+thermalFactor d t/order d = (order d+thermalFactor d t)/order d by
      rw [add_div,div_self hq.ne'] ]
  ring

theorem zero_rent (hs : Standard μ) (hk : AxialData μ k)
    (R : Clock) (G : Gauge) (p : Space d) (T t : ℝ) :
    rent R G μ k p T t = 0 := by
  rw [rent,Turn.extra]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hm : Turn.missing k i j = 0
  · rw [hm,zero_mul]
  obtain ⟨hi,hj,_⟩ := Turn.indices hm
  simp [Turn.provision,Turn.supplement,diffusivity,hk.cold hs hi,hk.cold hs hj]

#print axioms forcing_line
#print axioms zero_rent

end Line

end Dual

end
end Landau.Sharp
