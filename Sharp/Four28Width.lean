module
public import Sharp.Four28Data
public import Sharp.Line28Price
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

theorem drift_eq (t : ℝ) :
    Axial.drift (order 4) (thermalFactor 4 t) (Axial.timeX t) = heatDrift t := by
  rw [Axial.drift,q,R,unit_eq,Axial.n,heatDrift,heatu]
  norm_num

theorem moment_eq (t : ℝ) :
    Axial.moment (order 4) (thermalFactor 4 t) (retained 4 t) = heatMoment t := by
  rw [Axial.moment,q,R,retained_eq,Axial.n,heatMoment]
  ring

theorem heat_low (t : ℝ) :
    Axial.low (order 4) (thermalFactor 4 t) (Axial.timeX t) = heatLow t := by
  rw [Axial.low,Four.drift_eq,Axial.s,unit_eq]
  rfl

theorem heat_high (t : ℝ) :
    Axial.high (order 4) (thermalFactor 4 t) (Axial.timeX t) = heatHigh t := by
  rw [Axial.high,Four.drift_eq,Axial.s,unit_eq,q]
  rfl

theorem u_eq (t : ℝ) : Line.U 4 t = heatU t := by
  rw [Line.U,Axial.U,heat_low,heat_high,Four.drift_eq,moment_eq,← Line.cap,cap_eq]
  rfl

theorem v_eq (t : ℝ) : Line.V 4 t = heatV t := by
  rw [Line.V,Axial.V,heat_low,heat_high,Four.drift_eq,moment_eq,q,R]
  rfl

theorem credit_eq (t : ℝ) : credit 4 t (heatPhi t) = heatL t := by
  rw [credit,q,top_eq,Four.low_eq,Axial.s,unit_eq,heatL,heatu]
  norm_num

#print axioms u_eq
#print axioms v_eq
#print axioms credit_eq

end Four

end Dual

end
end Landau.Sharp
