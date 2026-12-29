module
public import Sharp.SplitHeat29RectangleState
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Rectangle
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.Axial
variable {T x y z j u U w P B K D M R₀ : ℝ}

variable {p : Box}

def wh (T : ℝ) := 1/(2*(scale T)^3)
def wc (T : ℝ) := (1-scale T)/(scale T)^2
def back (d : ℕ) (T t : ℝ) := decay (1+beta d) (T-t)

namespace State
variable (v : State d T t p)
include v

theorem slow : Real.exp (2*(t-T)) = p.U/p.u := by
  rw [← v.unit,← v.final_unit,← Real.exp_sub]
  congr 1
  ring

theorem rapid : Real.exp (fast d*(t-T)) = p.U/p.u*back d T t := by
  rw [← v.slow,back,decay,← Real.exp_add]
  unfold fast beta
  congr 1
  ring

theorem back_range : p.coord (back d T t) ∈ Icc 0 p.H := by
  have hj := j_pos v.two
  have ht := sub_nonneg.mpr v.time.2
  refine Box.coord_range v.good ?_ ?_
  · exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  rw [← v.slow,Box.n,← v.rank,back,show (2:ℝ)*(t-T) = -2*(T-t) by ring]
  rcases ht.eq_or_lt with he|he
  · simp [← he,decay]
  exact power_large he (by linarith)

theorem prices :
    R d (wh T) (wc T) T t = p.high (p.coord (back d T t)) ∧
    L d (wh T) (wc T) T t = p.low (p.coord (back d T t)) := by
  unfold R L BeamModel.weight wh wc
  rw [v.q,v.d_eq,v.slow,v.rapid,v.last]
  exact Box.adjoint v.good _

#print axioms back_range
#print axioms prices
end State

end Rectangle

end SplitHeat
end Dual
end
end Landau.Sharp
