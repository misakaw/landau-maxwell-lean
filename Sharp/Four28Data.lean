module
public import Sharp.Line28Force
public import Sharp.HigherBeam28HeatScalar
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

namespace Four
open Delta Delta.Axes Line
variable {k : Fin 4} {T : ℝ}

theorem q : order 4 = 3 := by norm_num [order]

theorem relax : relaxationRate 4 = 16/3 := by norm_num [relaxationRate,q]

theorem R (t : ℝ) : thermalFactor 4 t = heatR t := by rw [thermalFactor,relax,heatR]

theorem retained_eq (t : ℝ) : retained 4 t = heatT t := by
  have hd : Chord.damp 4 = 14/3 := by norm_num [Chord.damp,q]
  rw [retained,hd,heatT]

theorem sq_exp (t : ℝ) : Real.exp (-2*t)^2 = Real.exp (-4*t) := by
  rw [sq,← Real.exp_add]
  congr 1
  ring

theorem base_eq (t : ℝ) : Line.base 4 t = 4*Real.exp (-4*t) := by
  rw [Line.base,Two.massB,q,unit_eq,sq_exp]
  norm_num

theorem cap_eq (t : ℝ) : cap 4 t = heatCap t := by
  rw [cap,Axial.cap,q,R,unit_eq,sq_exp,heatCap]
  norm_num

theorem speed_eq (t : ℝ) :
    Two.speed (order 4) (thermalFactor 4 t) = (8/3)*heatR t := by
  rw [Two.speed,q,R,Axial.n]
  ring

theorem top_eq (t : ℝ) (h : ℝ) :
    top 4 t (heatPhi t) h = heatA0 t + h/heatCap t := by
  rw [top,cap_eq,base_eq,speed_eq,q,heatA0]
  ring

theorem low_eq (t : ℝ) (h : ℝ) :
    Line.low 4 t (heatPhi t) h = heatD0 t + h/heatE t := by
  rw [Line.low,speed_eq,R,heatD0,heatE]
  ring

theorem correction_eq (t : ℝ) :
    Line.correction 4 t (heatPhi t) = heatZ t := by
  rw [Line.correction,speed_eq,q,R,heatZ]
  ring

theorem f_eq (t : ℝ) :
    Line.hot 4 t (heatPhi t) (heatRate t) (heatH t) (heatVRate t) = heatF t := by
  rw [Line.hot,R,top_eq,Four.low_eq]
  rfl

theorem g_eq (t : ℝ) :
    Line.cold 4 t (heatPhi t) (heatRate t) (heatH t) (heatVRate t) = heatG t := by
  rw [Line.cold,q,R,base_eq,top_eq,Four.low_eq,correction_eq]
  rfl

#print axioms f_eq
#print axioms g_eq

end Four

end Dual

end
end Landau.Sharp
