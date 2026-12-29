module
public import Sharp.SplitHeat29FlameTube
public import Sharp.SplitHeat29ArcFinal
public import Sharp.Beam28Frame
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
open Rectangle
variable {t : ℝ} {k : Fin d}

theorem flow (hd : 4 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hy : scale t ≤ 1/10)
    (hk : MinDiffusion (ν 0) (diffusivity (ν 0) k))
    (ha : 8*(order d*diffusivity (ν 0) k) ≤ (d:ℝ)*scale t^3) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  let : NeZero d := ⟨by omega⟩
  have hd' := hv.dim
  have hq := order_pos hd'
  have hh (i) : Velocity.diagonal (ν 0) i ≤ Velocity.diagonal (ν 0) k := by
    have h := (div_le_div_iff_of_pos_right hq).mp (hk.2.2 i)
    linarith only [h]
  obtain ⟨E,_,_,_⟩ := universal_realization hd'
  by_contra! hx
  obtain ⟨ρ,hρ,hfew,hdiag,hu⟩ := atomic_violation E hd' hv ht (by positivity) hx
  have : IsProbabilityMeasure ρ := hρ.prob
  obtain ⟨_,_,B,hC⟩ := FewAtoms.cloud hfew hρ.prob
  have hmax (i) : Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k := by
    rw [hC,hdiag,hdiag]
    exact hh i
  have hδ : diffusivity B.start k = diffusivity (ν 0) k := by
    rw [hC,diffusivity,hdiag]
    rfl
  obtain ⟨hν,he⟩ := E.velocity_solution hρ hd'
  exact hu.not_ge (cloud_bound hd hν (he.trans hC.symm) hmax ht hy (by rw [hδ]; exact ha))

/-- Any line in the original coordinates can witness the small transverse energy.
The initial measure need not have a density or finite higher moments. -/
theorem tube (hd : 4 ≤ d) (hv : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    {w : Space d} (hw : r2 w = 1)
    (he : 8*Thin.transverse (ν 0) w ≤ (d:ℝ)*scale t^3) : ScaledD ν t ≤ (d:ℝ)+1 := by
  rcases le_total (1/10:ℝ) (scale t) with h|h
  · exact Arc.all_weak hv.dim hv hn ht h
  obtain ⟨η,i,hm,hi,hj,hx⟩ := line_frame hv hn hw
  rw [← hx t ht]
  exact flow hd hm ht h hi (by linarith only [he,hj])

theorem weak_bound (hd : 4 ≤ d) (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    (hy : 1 ≤ 10*scale t+scale t^2) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  by_cases h : Wing.wide (ν 0) t
  · exact Arc.parabola hw.dim hw hn ht h
  unfold Wing.wide at h
  push Not at h
  obtain ⟨w,hu,he⟩ := h
  refine tube hd hw hn ht hu ?_
  linarith only [he,mul_nonneg (show 0 ≤ (d:ℝ)*scale t by
    have := positive ht; positivity) (sub_nonneg.mpr hy)]

#print axioms flow
#print axioms tube
#print axioms weak_bound

end Flame

end SplitHeat
end Dual
end
end Landau.Sharp
