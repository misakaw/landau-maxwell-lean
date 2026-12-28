module
public import Sharp.Arc28Extract
public import Sharp.Arc28Allowance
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


open TiltMixed
set_option maxHeartbeats 10000000
set_option maxRecDepth 4000

theorem marginU (q y : ℝ) :
    28/100*denominatorAt q y .u2 - numeratorAt q y (solution q) .u2 =
    (1-q)^5*certU0 q := by
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,bias,mult,
    omega,j₁,j₂,loss,certU0,certU0P,certU0N,interior,natSum]
  ring

theorem controlU (h : Range q y) :
    extracts q y (solution q) .u2 ≤ 28/100 := by
  rw [extracts,div_le_iff₀ (denominator_pos h _),← sub_nonneg,marginU]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h.lt.le) _)
    (certU0_nonneg ⟨h.floor,h.lt.le⟩)

#print axioms controlU

theorem marginV (q y : ℝ) :
    501/1000*denominatorAt q y .v2 - numeratorAt q y (solution q) .v2 =
    (1-q)^4*certV0 q := by
  norm_num [denominatorAt,numeratorAt,solution,powers,denominator,value,bias,mult,
    omega,j₁,j₂,loss,certV0,certV0P,certV0N,interior,natSum]
  ring

theorem controlV (h : Range q y) :
    extracts q y (solution q) .v2 ≤ 501/1000 := by
  rw [extracts,div_le_iff₀ (denominator_pos h _),← sub_nonneg,marginV]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h.lt.le) _)
    (certV0_nonneg ⟨h.floor,h.lt.le⟩)

#print axioms controlV

end Arc

end
end Landau.Sharp
