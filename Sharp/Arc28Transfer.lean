module
public import Sharp.Arc28Extract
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


open TiltMixed PlaneHeat

set_option maxHeartbeats 9000000
set_option maxRecDepth 6000

theorem axisForm_continuous (y : ℝ) :
    Continuous (fun z : ℝ × Vector => axisForm z.1 y z.2) := by
  unfold axisForm projAx j₁ j₂ loss omega amp
  fun_prop

theorem sideForm_continuous (y : ℝ) :
    Continuous (fun z : ℝ × Vector => sideForm z.1 y z.2) := by
  unfold sideForm projLat j₁ j₂ loss omega amp
  fun_prop

theorem covForm_continuous (y : ℝ) :
    Continuous (fun z : ℝ × Vector => covForm z.1 y z.2) := by
  unfold covForm projCov j₁ j₂ loss omega amp
  fun_prop

theorem projected_continuous (y : ℝ) :
    Continuous (fun z : ℝ × Vector => projected z.1 y z.2) := by
  have ha := axisForm_continuous y
  have hb := sideForm_continuous y
  have hc := covForm_continuous y
  unfold projected lowerDet radius loss amp
  fun_prop

theorem numerator_continuous (y : ℝ) (i : TiltMixed.Test) :
    Continuous (fun z : ℝ × Vector => numeratorAt z.1 y z.2 i) := by
  cases i
  case time => exact projected_continuous y
  all_goals
    simp only [numeratorAt,bias,mult,j₁,j₂,loss,omega,amp]
    fun_prop

theorem denominator_continuous (y : ℝ) (i : TiltMixed.Test) :
    Continuous (fun z : ℝ × Vector => denominatorAt z.1 y i) := by
  cases i <;> simp only [denominatorAt,timeDen,lowerDet,radius,loss,omega,amp] <;> fun_prop

theorem extracts_continuous (h : Range q y) (M : Vector) (i : TiltMixed.Test) :
    ContinuousAt (fun z : ℝ × Vector => extracts z.1 y z.2 i) (q,M) :=
  (numerator_continuous y i).continuousAt.div (denominator_continuous y i).continuousAt
    (denominator_pos h i).ne'

#print axioms extracts_continuous

end Arc

end
end Landau.Sharp
