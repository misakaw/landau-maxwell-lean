module
public import Sharp.PeakSection28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}




/-- Extend the optimal scaled profile to the left by the sharp initial
limit. At every positive time this uses the original smooth class. -/
def profile (d : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then scaledSupremum d t else (d:ℝ)+1

theorem profile_pos (ht : 0 < t) : profile d t = scaledSupremum d t := ite_eq_left ht

@[simp] theorem profile_zero (d : ℕ) : profile d 0 = (d:ℝ)+1 := ite_eq_right (lt_irrefl _)

variable [NeZero d]

theorem profile_continuous (hd : 2 ≤ d) : Continuous (profile d) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · have he : profile d =ᶠ[𝓝 t] fun _ => (d:ℝ)+1 := by
      filter_upwards [gt_mem_nhds ht] with a ha using ite_eq_right ha.not_gt
    exact continuousAt_const.congr he.symm
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · have he : profile d =ᶠ[𝓝[≤] (0:ℝ)] fun _ => (d:ℝ)+1 := by
        filter_upwards [self_mem_nhdsWithin] with a ha
        exact ite_eq_right (show a ≤ 0 from ha).not_gt
      exact continuousWithinAt_const.congr_of_eventuallyEq he (profile_zero d)
    · rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,profile_zero]
      apply (sharp_short_time hd).congr'
      filter_upwards [self_mem_nhdsWithin] with a ha using (profile_pos ha).symm
  · have he : profile d =ᶠ[𝓝 t] scaledSupremum d := by
      filter_upwards [lt_mem_nhds ht] with a ha using profile_pos ha
    exact (continuous_section hd ht).congr he.symm

theorem profile_le (hd : 2 ≤ d) (t : ℝ) : profile d t ≤ Twin.bestConstant d := by
  by_cases ht : 0 < t
  · obtain ⟨m,_,x,hx,h⟩ := section_max hd ht
    rw [profile_pos ht,← h]
    exact value_le hd hx ht
  rw [profile,ite_eq_right ht]
  exact (Twin.proposition_eight hd).1

theorem profile_max (hd : 2 ≤ d) :
    ∃ t : ℝ, 0 ≤ t ∧ scale t ≤ 13/16 ∧ profile d t = Twin.bestConstant d := by
  rcases (Twin.proposition_eight hd).1.eq_or_lt with he|he
  · exact ⟨0,le_rfl,by norm_num [scale],(profile_zero d).trans he⟩
  obtain ⟨m,_,x,t,hx,ht,hb,h⟩ := attain hd he
  exact ⟨t,ht.le,hb,le_antisymm (profile_le hd t)
    (h.symm.trans_le ((section_upper hd hx ht).trans_eq (profile_pos ht).symm))⟩

#print axioms profile_continuous
#print axioms profile_max

end Peak

end
end Landau.Sharp
