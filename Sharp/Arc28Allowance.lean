module
public import Sharp.Arc28Reduce01
public import Sharp.Arc28Reduce2
public import Sharp.Arc28Reduce34
public import Sharp.Arc28Certificate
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

set_option maxRecDepth 6000
set_option maxHeartbeats 20000000

theorem control0 (q : ℝ) :
    reduced0 q = certT0 q := by
  norm_num [reduced0,residual0,value,
    certT0,certT0P,certT0N,interior,natSum]
  ring

theorem control1 (q : ℝ) :
    4*reduced0 q+3/5*reduced1 q = certT1 q := by
  norm_num [reduced0,residual0,reduced1,residual1,value,
    certT1,certT1P,certT1N,interior,natSum]
  ring

theorem control2 (q : ℝ) :
    6*reduced0 q+9/5*reduced1 q+9/25*reduced2 q = certT2 q := by
  norm_num [reduced0,residual0,reduced1,residual1,reduced2,residual2,value,
    certT2,certT2P,certT2N,interior,natSum]
  ring

theorem control3 (q : ℝ) :
    4*reduced0 q+9/5*reduced1 q+18/25*reduced2 q+27/125*reduced3 q = certT3 q := by
  norm_num [reduced0,residual0,reduced1,residual1,reduced2,residual2,reduced3,residual3,value,
    certT3,certT3P,certT3N,interior,natSum]
  ring

theorem control4 (q : ℝ) :
    reduced0 q+3/5*reduced1 q+9/25*reduced2 q+27/125*reduced3 q+81/625*reduced4 q = certT4 q := by
  norm_num [reduced0,residual0,reduced1,residual1,reduced2,residual2,reduced3,residual3,reduced4,residual4,value,
    certT4,certT4P,certT4N,interior,natSum]
  ring

theorem time_allowance (h : Range q y) :
    projected q y (solution q) ≤ 152/100*timeDen q y := by
  have hq : q ∈ Icc (15/16:ℝ) 1 := ⟨h.floor,h.lt.le⟩
  rw [← sub_nonneg,factor_time,reduced0_id,reduced1_id,reduced2_id,reduced3_id,reduced4_id]
  have hd := quartic_nonneg (a:=reduced0 q) (b:=reduced1 q) (c:=reduced2 q)
    (d:=reduced3 q) (e:=reduced4 q) h.side
    (by rw [control0];exact certT0_nonneg hq)
    (by rw [control1];exact certT1_nonneg hq)
    (by rw [control2];exact certT2_nonneg hq)
    (by rw [control3];exact certT3_nonneg hq)
    (by rw [control4];exact certT4_nonneg hq)
  apply le_trans (mul_nonneg (show 0 ≤ (1-q)^10 by positivity) hd)
  unfold quartic
  exact le_of_eq (by ring)

theorem time_bound (h : Range q y) :
    projected q y (solution q)/timeDen q y ≤ 152/100 := by
  have hd := h.det_pos
  have hx := h.x_pos
  have hz := h.speed
  exact (div_le_iff₀ (show 0 < timeDen q y by unfold timeDen; positivity)).mpr (time_allowance h)

#print axioms time_bound

end Arc

end
end Landau.Sharp
