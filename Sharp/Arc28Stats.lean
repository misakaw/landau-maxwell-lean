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


open PlaneHeat PlaneBox TiltMixed
set_option maxHeartbeats 11000000

def width2 (p x y : ℝ) :=
  let A := floorH p y
  let α := amp x y
  A^2+2*A*α*p*(1+2*p)/3+α^2*p^2*(13+52*p+70*p^2+60*p^3+15*p^4)/90

theorem statistic_unit (h : Range q y) :
    extracts q y (solution q) .unit = 1 := by
  apply (div_eq_iff (denominator_pos h .unit).ne').mpr
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value]

theorem statistic_g2 (h : Range q y) :
    extracts q y (solution q) .g2 = secondK (q^2) := by
  apply (div_eq_iff (denominator_pos h .g2).ne').mpr
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,secondK,loss]
  ring

theorem statistic_g4 (h : Range q y) :
    extracts q y (solution q) .g4 = fourthK (q^2) (loss q) := by
  apply (div_eq_iff (denominator_pos h .g4).ne').mpr
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,fourthK,loss]
  ring

theorem statistic_q2 (h : Range q y) :
    extracts q y (solution q) .q2 = q^2/2 := by
  apply (div_eq_iff (denominator_pos h .q2).ne').mpr
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,loss]
  ring

theorem statistic_q4 (h : Range q y) :
    extracts q y (solution q) .q4 = fourthG (q^2) (loss q) := by
  apply (div_eq_iff (denominator_pos h .q4).ne').mpr
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,fourthG,loss]
  ring

theorem statistic_vq (h : Range q y) :
    extracts q y (solution q) .vq = q^2/2-loss q/4+3*loss q*q^2/8 := by
  apply (div_eq_iff (denominator_pos h .vq).ne').mpr
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,bias,mult,omega,j₂,loss]
  ring

theorem statistic_hot (h : Range q y) :
    extracts q y (solution q) .hot = 1+q^2+(q^2)^2+y*(q^2)^3 := by
  apply (div_eq_iff (denominator_pos h .hot).ne').mpr
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,amp,loss]
  ring

theorem statistic_cold (h : Range q y) :
    extracts q y (solution q) .cold = 1+amp (loss q) y*(q^2)^3 := by
  apply (div_eq_iff (denominator_pos h .cold).ne').mpr
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,amp,loss]
  ring

theorem statistic_hot2 (h : Range q y) :
    extracts q y (solution q) .hot2 = width2 (q^2) (loss q) y := by
  apply (div_eq_iff (denominator_pos h .hot2).ne').mpr
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,width2,floorH,band,amp,loss]
  ring

#print axioms statistic_hot2

end Arc

end
end Landau.Sharp
