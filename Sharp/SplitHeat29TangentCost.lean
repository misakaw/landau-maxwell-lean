module
public import Sharp.SplitHeat29TangentPrices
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

def costInc (d : ℕ) (T δ s : ℝ) :=
  hotP d T s*((W d s)^2/(2*thermalFactor d s)+(Orbit.clock.c s)^2*
    thermalFactor d s/2+8*s*right d T s)+
  order d*coldP d T s*(2*right d T s*(-beta d*drive d s-2*beta d*s)+
    2*beta d*thermalFactor d s*(right d T s)^2-
    (Orbit.clock.c s)^2*thermalFactor d s/2+δ*spreadCost d T s)

theorem cost_diag (hd : 2 ≤ d) (hs : s ∈ Ioc 0 T) (δ : ℝ) :
    δ*axInc d T s+order d*sideInc d T δ s δ = δ*costInc d T δ s := by
  have hq := order_pos hd
  have hl := p_pos hd hs
  have hr := thermalFactor_pos d s
  unfold axInc sideInc costInc coldSlope coldShift beta
  field_simp
  ring

theorem cost_le (hd : 2 ≤ d) (hm : Standard μ) (k : Fin d) (hδ : diffusivity μ k ≤ 1/2)
    (hs : s ∈ Ioc 0 T) :
    cost (star k) (prescribed μ s)
      (Orbit.N (gauge T (diffusivity μ k)) (scheme μ k T) k s)
      (axis k (hotP d T s) (coldP d T s)) (Orbit.clock.c s) (Orbit.clock.u s)
      (clockTemp μ s) ≤
    axial0 d T s+order d*side0 d T s+diffusivity μ k*costInc d T (diffusivity μ k) s := by
  change (∑ i, localCost μ k T s i) ≤ _
  let F := fun z => side0 d T s+sideInc d T (diffusivity μ k) s z
  refine le_trans (b:=axial0 d T s+diffusivity μ k*axInc d T s+
    order d*F (diffusivity μ k)) ?_ ?_
  · refine bound_affine hd hm k F (local_hot hd hm k hs)
      (fun _ hi => local_cold hd hm hi hδ hs) ?_ rfl
    intro x
    unfold F sideInc
    ring
  unfold F
  rw [← cost_diag hd hs]
  exact le_of_eq (by ring)

#print axioms cost_diag
#print axioms cost_le

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
