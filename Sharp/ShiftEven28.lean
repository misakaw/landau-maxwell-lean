module
public import Sharp.ShiftSource28
public import Sharp.ShiftIso28
public import Sharp.ShiftGrowth28
public import Sharp.ShiftCompact28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d] {j : Fin d} {x w : Space d} {E : Experiment d} {K : ℝ}

theorem kernel_zero (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (x : Space d) :
    tagLaw μ x 1 t = law (logMix (tagResidualCurve μ 0 x t) 1 (bandClock d 0 t)) :=
  CommonLinear.heat hd hs ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩ x zero_lt_one ht

theorem branch_even (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (hw : w j = 0) (a z : ℝ) :
    branch μ j t a w (-z) = branch μ j t a w z := by
  let x := a • e j + (Real.sqrt t*z) • w
  have hl (y) := tagResidualSystem_linear_solution hs hd le_rfl (hs.diffusivity_nonneg hd) y
  have hp (y) : IsProbabilityMeasure (tagResidualCurve μ 0 y t) := (hl y).prob t ht.le
  have hm (y) : SecondMoments (tagResidualCurve μ 0 y t) := (hl y).second t ht.le
  have := hp x
  have := hp (mirror j x)
  change Moving.H (tagLaw μ (a • e j + (Real.sqrt t*(-z)) • w) 1 t) =
    Moving.H (tagLaw μ x 1 t)
  rw [← mirrored_label j hw,kernel_zero hd hs ht,kernel_zero hd hs ht]
  exact (smooth_iso (J := mirrorEquiv j) (bandClock_pos_of_pos hd le_rfl zero_le_one ht)
    (hm x) (hm (mirror j x)) (residual_mirror j hd hs ht.le x) (mirror_volume j) (mirror_iso j)).symm

theorem energy_branch (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (j : Fin d) (a : ℝ)
    (hm : Model E.P (noiseScale d t) (source E μ t (a • e j)) (scaledV E μ t w)) :
    energy E.P (noiseScale d t) (source E μ t (a • e j)) (scaledV E μ t w) =
      branch μ j t a w := by
  funext z
  let x := a • e j + (Real.sqrt t*z) • w
  have hl := tagResidualSystem_linear_solution hs hd le_rfl (hs.diffusivity_nonneg hd) x
  have hp : IsProbabilityMeasure (tagResidualCurve μ 0 x t) := hl.prob t ht.le
  have := hm.centers_prob z
  change Moving.H (law (field E.P _ _ _ z)) = Moving.H (tagLaw μ x 1 t)
  rw [kernel_zero hd hs ht,field,noise_sq hd ht]
  exact (smooth_sub (μ := tagResidualCurve μ 0 x t) (bandClock_pos_of_pos hd le_rfl zero_le_one ht) (hl.second t ht.le)
    (hm.centers_second (source_mem E hd hs ht _) z) _
    (translated_centers hd ht E μ (a • e j) w z)).symm

#print axioms branch_even
#print axioms energy_branch

end Shift

end
end Landau.Sharp
