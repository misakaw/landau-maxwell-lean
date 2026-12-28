module
public import Sharp.ShiftRegular28
public import Sharp.ShiftMotion28Experiment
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


variable [NeZero d] {j : Fin d}

/-- Controls uniform over all labels, prescribed laws and axes,
including laws with unbounded support and arbitrary degeneracy. -/
theorem regular_all (hd : 2 ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure (Space d), Standard μ →
      ∀ j : Fin d, ∀ t, 0 < t → t ≤ 1/2 → SmoothRays μ j t B := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨K,hK,hv⟩ := response_quota hd
  refine ⟨_,quota_pos hd hK,?_⟩
  intro μ hs j t ht ht' a w hw hw'
  have hv' := hv E μ w hw' t ht (ht'.trans (by norm_num))
  obtain ⟨G,A,ha⟩ := branch_control (E := E) hd hs ht ht' hw a hK hv'.1 hv'.2
  exact control_deriv ha

theorem dilation_diff (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (ht' : t ≤ 1/2)
    (j : Fin d) (x : Space d) (hz : 0 ≤ s) :
    DifferentiableAt ℝ (dilation μ j t x) s := by
  obtain ⟨B,_,hB⟩ := regular_all hd
  exact ((hB μ hs j t ht ht').dilation_deriv ht x hz).1

#print axioms regular_all
#print axioms dilation_diff

end Shift

end
end Landau.Sharp
