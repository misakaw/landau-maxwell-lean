module
public import Sharp.SplitHeat29BandCloud
public import Sharp.RampEarly
public import Sharp.SplitHeat29RectangleWeak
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

namespace Band
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreBand
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

theorem full_flow (hd : 4 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hy : scale t ∈ Icc (1/10:ℝ) (1/3)) : ScaledD ν t ≤ (d:ℝ)+1 := by
  let : NeZero d := ⟨by omega⟩
  have hd' := hv.dim
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (Velocity.diagonal (ν 0))
    Finset.univ_nonempty
  have hh (i) := hk i (Finset.mem_univ i)
  by_cases hw : diffusivity (ν 0) k ≤ (1+beta d)*scale t
  · obtain ⟨E,_,_,_⟩ := universal_realization hd'
    by_contra! hx
    obtain ⟨ρ,hρ,hfew,hdiag,hu⟩ := atomic_violation E hd' hv ht (by positivity) hx
    have : IsProbabilityMeasure ρ := hρ.prob
    obtain ⟨_,_,B,hC⟩ := FewAtoms.cloud hfew hρ.prob
    have hmax (i) : Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k := by
      rw [hC,hdiag,hdiag]
      exact hh i
    have hδ : diffusivity B.start k ≤ (1+beta d)*scale t := by
      rw [hC,diffusivity,hdiag]
      exact hw
    obtain ⟨hν,he⟩ := E.velocity_solution hρ hd'
    exact hu.not_ge (cloud_bound hd hν (he.trans hC.symm) hmax ht hy hδ)
  have hq := order_pos hd'
  have hn : (d:ℝ)/order d = 1+beta d := by unfold beta; field_simp; unfold order; ring
  apply ramp_early hv ht
  intro i
  rw [rampWidth,hn]
  exact (le_of_not_ge hw).trans (div_le_div_of_nonneg_right (sub_le_sub_left (hh i) _) hq.le)

theorem weak_bound (hd : 4 ≤ d) (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    (hy : scale t ∈ Icc (1/10:ℝ) (1/3)) : ScaledD ν t ≤ (d:ℝ)+1 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  exact full_flow hd hm ht hy

#print axioms full_flow
#print axioms weak_bound

end Band

end SplitHeat
end Dual
end
end Landau.Sharp
