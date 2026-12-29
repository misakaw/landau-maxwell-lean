module
public import Sharp.SplitHeat29TangentCloud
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

variable [NeZero d]

theorem cone (h : Ready d t) (hspin : SpinBound d t)
    (hv : MomentFlow ν) (hk : MinDiffusion (ν 0) (diffusivity (ν 0) k))
    (hδ : diffusivity (ν 0) k ≤ scale t) :
    ScaledD ν t + t/4 + 1/32*(diffusivity (ν 0) k/t) ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have ht := h.pos
  have he : diffusivity (ν 0) k/t ≤ 2 := (div_le_iff₀ ht).mpr
    (hδ.trans (Shift.scale_top t))
  let C := (d:ℝ)+1-1/32*(diffusivity (ν 0) k/t)-t/4
  have hC : 0 ≤ C := by
    unfold C
    linarith only [he,h.small,Nat.cast_nonneg (α:=ℝ) d]
  suffices ScaledD ν t ≤ C by unfold C at this;linarith only [this]
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  by_contra! hx
  obtain ⟨ρ,hρ,hfew,hdiag,hu⟩ := atomic_violation E hd hv ht hC hx
  have : IsProbabilityMeasure ρ := hρ.prob
  obtain ⟨_,_,B,hB⟩ := FewAtoms.cloud hfew hρ.prob
  have hm (i : Fin d) : Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k := by
    rw [hB,hdiag,hdiag]
    have hh := hk.2.2 i
    unfold diffusivity at hh
    have hi := (div_le_div_iff_of_pos_right (order_pos hd)).mp hh
    linarith only [hi]
  have he' : diffusivity B.start k = diffusivity (ν 0) k := by rw [hB,diffusivity,hdiag];rfl
  obtain ⟨hν,h₀⟩ := E.velocity_solution hρ hd
  have hh := cloud h hspin hν (h₀.trans hB.symm) hm (he'.trans_le hδ)
  rw [he'] at hh
  unfold C at hu
  linarith only [hh,hu]

#print axioms cone

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
