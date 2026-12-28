module
public import Sharp.BlurFisher28
public import Sharp.BlurReduction28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {u δ c B : ℝ} {η : Measure (Space 2)} {j i : Fin 2}

variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {ξ : Curve 2}


theorem true_chord (hs : Standard A.start) (ht : 0 < t) (i : Fin 2) :
    tagInfo A (tagLogKernel A 0 t) i ≤ chordInfo A.start 0 2 t i := by
  have h₀ : MinDiffusion A.start 0 :=
    ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg le_rfl⟩
  have hm (j : Fin 2) : diffusivity A.start j ≤ 2 := by
    have he := hs.diag_nonneg j
    rw [temp_two (j:=j) rfl] at he
    linarith
  exact tag_info_bound fun k =>
    chord_tag_info le_rfl hs h₀ (by norm_num) le_rfl hm ht k i
      (tag_prepared le_rfl hs h₀ ht k).1 (Shift.actual_logs le_rfl hs ht k).2

theorem score_control (ht : 0 < t) (h : scale t ≤ 1/1000) : ScoreControl t := by
  intro ι _ A hs j hd
  have hδ := hs.diffusivity_nonneg le_rfl j
  have hu : 1-scale t = Real.exp (-2*t) := by rw [scale,sub_sub_cancel]
  have he : PlaneAxis.R t = (1-scale t)^4 := (PlaneAxis.thermal_two t).symm.trans (thermal hu)
  have hv : PlaneAxis.u t = 1-scale t := hu.symm
  have hw : PlaneAxis.s t = scale t := rfl
  constructor
  · refine (sub_le_sub (true_chord hs ht j) (le_refl (1/clockVar A.start t j))).trans ?_
    rw [chord_hot_general rfl,hot_var hu rfl,PlaneAxis.B,PlaneAxis.M,hw,hv,he]
    exact hot_small_defect _ _ (scale_range ht).1 h hδ hd
  intro i hi
  refine (sub_le_sub (true_chord hs ht i) (le_refl (1/clockVar A.start t i))).trans ?_
  rw [chord_cold_general hs rfl hi,cold_var hs hu rfl hi,PlaneAxis.B,PlaneAxis.M,hw,hv,he]
  exact cold_small_defect _ _ (scale_range ht).1 h hδ hd

theorem short_reduction :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ReferenceBounds t →
      ∀ ξ : Curve 2, MomentFlow ξ → ScaledD ξ t ≤ 3 := by
  filter_upwards [small_scale,reduction] with t ht hh
  exact hh (score_control ht.1 ht.2.2)

#print axioms score_control
#print axioms short_reduction

end Blur.Plane

end
end Landau.Sharp
