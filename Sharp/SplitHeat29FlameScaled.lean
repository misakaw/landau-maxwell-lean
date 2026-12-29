module
public import Sharp.SplitHeat29FlamePhysical
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Flame
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreFlame
open Band (mix Flat mix_sq mix_le wall wall_input elapsed ratio high major
  profile weightsAt scheme valid positive_weight match_weight vertex cold_info
  principal H0 H0_deriv width portion portion_eq tangent_sq)
namespace Tray
variable {p : Tray} {g a : ℝ}
namespace Good
variable (hp : p.Good)
include hp

theorem rr_pos (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.rr a :=
  mul_pos hp.norm_pos (hp.prices ha).1

theorem ll_pos (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.ll a :=
  mul_pos hp.norm_pos (hp.prices ha).2

theorem sup_pos (ha : a ∈ Icc (2:ℝ) 3) : 0 < p.sup a :=
  mul_pos hp.norm_pos ((hp.prices ha).1.trans_le (hp.top ha).1)

theorem ll_eq (a : ℝ) : p.q*(p.ll a-p.anchor) = p.extra a := by
  have he : p.norm*(p.u^2*p.B0) = p.anchor := by
    have := hp.u0
    have := hp.B0pos
    have := hp.y0
    unfold norm anchor
    field_simp
  have := hp.hj.1
  rw [ll,l,mul_add,he]
  unfold extra q
  field_simp
  ring

theorem lead_eq : p.lead = p.L/(p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  unfold lead L c
  field_simp

theorem slope_eq : p.slope = p.B/(p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  unfold slope B c
  field_simp

theorem gap_eq : p.gap = p.C/(p.u*p.U) := by
  rw [gap,hp.slope_eq,hp.lead_eq,← sub_div]
  rfl

theorem β_eq : p.β = p.s*p.b/(2*p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  unfold β b X
  field_simp

theorem V_eq : p.V = p.s*p.v/(2*p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  rw [V,hp.β_eq]
  unfold α X v
  field_simp

theorem η_eq (ha : a ∈ Icc (2:ℝ) 3) :
    p.η a = p.E a/(p.u*p.U*p.l a) := by
  have := hp.u0
  have := hp.U0
  have := hp.norm_pos
  have := (hp.prices ha).2
  rw [η,hp.V_eq]
  unfold rr ll E
  field_simp

theorem heat_eq (g : ℝ) : p.heat g = p.H g/(p.u*p.U) := by
  have := hp.u0
  have := hp.U0
  rw [heat,hp.slope_eq,hp.β_eq]
  unfold α' H c
  field_simp
  ring

end Good
end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
