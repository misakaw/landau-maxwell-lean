module
public import Sharp.SplitHeat29ArcSource
public import Sharp.SplitHeat29CoolCloud
public import Sharp.SplitHeat29BandWeak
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

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
theorem reach (hs : 0 < s) (hy : s ≤ scale t) :
    ∃ a, 0 < a ∧ a ≤ t ∧ scale a = s := by
  have h : scale 0 = 0 := by simp [scale]
  have ht : 0 ≤ t := scale_order.mp (h.le.trans (hs.le.trans hy))
  have hc : Continuous scale :=
    continuous_iff_continuousAt.mpr (fun x => (Chord.scale_ode x).continuousAt)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc ht hc.continuousOn
    (show s ∈ Icc (scale 0) (scale t) from ⟨h.le.trans hs.le,hy⟩)
  exact ⟨a,lt_of_le_of_ne ha.1 (by rintro rfl; linarith only [hs,h,he]),ha.2,he⟩

/-- For a hot axis, a small minimum diffusivity at time zero gives
the starting reserve. This branch includes rank one. -/
theorem inner (hd : 4 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hs : scale t ∈ Icc (1/3:ℝ) (4/5)) (hm : ¬ MinDiffusion (ν 0) (1/4)) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hc {x : ℝ} (hx : 0 < x) (hy : scale x ∈ Icc (1/3:ℝ) (1/2)) :
      ScaledD ν x ≤ (d:ℝ)+19/20 := by
    refine Cool.full_flow hd hv hx hy ?_
    intro i hi
    have hh := Chord.hottest_min hv.dim (hv.normal 0 le_rfl) hi
    by_contra! h
    exact hm ⟨by norm_num,by norm_num,fun j => h.le.trans (hh.2.2 j)⟩
  have hb {x : ℝ} (hx : 0 < x) (hy : scale x ∈ Icc (1/3:ℝ) (5/8)) :
      ScaledD ν x ≤ (d:ℝ)+1 := by
    rcases le_total (scale x) (1/2) with hl|hl
    · exact (hc hx ⟨hy.1,hl⟩).trans (add_le_add le_rfl (by norm_num))
    obtain ⟨a,ha,hle,he⟩ := reach (by norm_num) hl
    exact first hd hv ha hle he hy.2 (hc ha (by rw [he]; norm_num))
  rcases le_total (scale t) (5/8) with hl|hl
  · exact hb ht ⟨hs.1,hl⟩
  obtain ⟨a,ha,hle,he⟩ := reach (by norm_num) hl
  exact final_leg hd hv ha hle he.ge hs.2 (hb ha (by rw [he]; norm_num))

theorem block (hd : 4 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hs : scale t ∈ Icc (1/3:ℝ) (4/5)) : ScaledD ν t ≤ (d:ℝ)+1 := by
  by_cases hm : MinDiffusion (ν 0) (1/4)
  · obtain ⟨a,ha,hle,he⟩ := reach (by norm_num) hs.1
    exact after_third hd hv ha hle he.ge hs.2 hm
      (Band.full_flow hd hv ha (by rw [he]; norm_num))
  exact inner hd hv ht hs hm

theorem full_flow (hd : 4 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hs : 1/10 ≤ scale t) : ScaledD ν t ≤ (d:ℝ)+1 := by
  rcases le_total (scale t) (1/3) with hl|hl
  · exact Band.full_flow hd hv ht ⟨hs,hl⟩
  rcases le_total (scale t) (4/5) with hu|hu
  · exact block hd hv ht ⟨hl,hu⟩
  obtain ⟨a,ha,hle,he⟩ := reach (by norm_num) hu
  exact fast_cutoff_continue hd hv ha hle he.ge (block hd hv ha (by rw [he]; norm_num))

theorem weak_bound (hd : 4 ≤ d) (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t)
    (hs : 1/10 ≤ scale t) : ScaledD ν t ≤ (d:ℝ)+1 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  exact full_flow hd hm ht hs

#print axioms full_flow
#print axioms weak_bound

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
