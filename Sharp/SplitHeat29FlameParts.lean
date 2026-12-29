module
public import Sharp.SplitHeat29FlameScaled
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

theorem hot_eq (g : ℝ) :
    p.hotRate g = p.hr g/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  have := hp.s0
  rw [hotRate,hp.β_eq,hp.V_eq]
  unfold c zz hr h
  field_simp
  ring

theorem cold_eq (g : ℝ) :
    p.coldRate g = p.cr g/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  rw [coldRate,hp.V_eq]
  unfold c zz cr
  field_simp
  ring

theorem base_eq :
    p.baseRate = p.base/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  rw [baseRate,hp.lead_eq,hp.β_eq]
  unfold c base
  field_simp
  ring

theorem tax_eq (a : ℝ) :
    p.surcharge a p.cap = p.norm*p.tax a/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  unfold surcharge sup c cap tax
  field_simp
  ring

theorem mean_eq (g : ℝ) (ha : a ∈ Icc (2:ℝ) 3) :
    p.ll a/2*p.meanCost g a =
      p.norm*(p.l a*(2*p.L*p.B-p.L^2)*p.m g+2*p.L*p.E a)/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  have := (hp.prices ha).2
  rw [meanCost,hp.lead_eq,hp.slope_eq,hp.η_eq ha]
  unfold ll
  field_simp

theorem rest_eq (hg : g ∈ Icc (1/10:ℝ) (1/4)) (ha : a ∈ Icc (2:ℝ) 3) :
    p.ll a/2*p.rest g a =
      p.norm*(p.j*(1-p.j)*(p.first g a^2/(p.M g*p.l a))+
        p.second g a^2/(p.N g*p.l a))/(2*p.u^2*p.U^2) := by
  have := hp.u0
  have := hp.U0
  have := (hp.prices ha).2
  obtain ⟨_,hM,hN⟩ := hp.denom hg
  rw [rest,hp.gap_eq,hp.η_eq ha]
  unfold ll first second
  field_simp

end Good
end Tray

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
