module
public import Sharp.SplitHeat29TangentPath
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

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

theorem slack (hd : 3 ≤ d) :
    ∀ᶠ T in 𝓝[>] (0:ℝ),
      BeamModel.principal d T (Orbit.clock.u T)+BeamModel.allowance d T T + T/4 ≤ (d:ℝ)+1 := by
  have hd' : 2 ≤ d := by omega
  have hp := factor_pos hd'
  have hm := Leading.allowance (j_pos hd').le (j_le hd)
  rw [n_eq] at hm
  have hlt : Leading.area (beta d) 1 + factor d * (1/3+1/4) < Leading.budget (beta d) := by
    unfold factor at hp ⊢
    linarith only [hp,hm]
  filter_upwards [(reserve_limit hd').eventually (lt_mem_nhds hlt),self_mem_nhdsWithin]
    with T hh ht
  have ht' : 0 < T := ht
  change _ < reserve d T at hh
  have hr : reserve d T = factor d*((d:ℝ)+1-BeamModel.principal d T (Orbit.clock.u T))/T := by
    unfold reserve factor
    ring
  rw [hr,lt_div_iff₀ ht'] at hh
  rw [BeamModel.allowance,div_self ht'.ne']
  field_simp
  linarith only [hh]

#print axioms slack

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
