module
public import Sharp.ShiftAverage28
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


variable {F : ℝ → ℝ} {u v C : ℝ}

/-- Integrate the radial slope estimate exactly, including the origin. -/
theorem quadratic_increment
    (hd : ∀ z, 0 ≤ z → DifferentiableAt ℝ F z ∧ deriv F z ≤ C*z)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    F v - F u ≤ C/2*(v^2-u^2) := by
  let G := fun z => C/2*z^2 - F z
  have hg (z : ℝ) (hz : 0 ≤ z) : HasDerivAt G (C*z - deriv F z) z := by
    have hh := (((hasDerivAt_id' z).pow 2).const_mul (C/2)).sub (hd z hz).1.hasDerivAt
    convert hh using 1
    norm_num
    ring
  have hg' : MonotoneOn G (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun z hz => (hg z hz).continuousAt.continuousWithinAt
    · exact fun z hz => (hg z (interior_subset hz)).differentiableAt.differentiableWithinAt
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hg z hz').deriv]
    exact sub_nonneg.mpr (hd z hz').2
  have hn := hg' (show u ∈ Ici (0:ℝ) from hu) (hu.trans hv) hv
  dsimp only [G] at hn
  linarith only [hn]

variable [NeZero d] {j : Fin d} {ε : ℝ}

theorem Rays.finite (hr : Rays μ j t ε) (ht : 0 < t) (x : Space d)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    dilation μ j t x v - dilation μ j t x u ≤ ε/2*(v^2-u^2)*(r2 (off j x)/t) := by
  refine (quadratic_increment (F := dilation μ j t x) (C := ε*(r2 (off j x)/t))
    (fun z hz => ?_) hu hv).trans_eq (by ring)
  exact ⟨(hr.dilation_bound ht x hz).1,(hr.dilation_bound ht x hz).2.trans_eq (by ring)⟩

theorem Rays.finite_average (hr : Rays μ j t ε) (hd : 2 ≤ d)
    (hc : Align.Comparison d) (hs : Standard μ) (ht : 0 < t)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    averageH μ μ j t v - averageH μ μ j t u ≤
      ε/2*(v^2-u^2)*(order d*(diffusivity μ j/t)) := by
  have := hs.prob
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  have hi := hc.dilation_integrable E hd hs ht hs.toSecondMoments j
  unfold averageH
  rw [← integral_sub (hi v) (hi u),← mul_div_assoc,← side_value hd hs j,← integral_div,
    ← integral_const_mul]
  exact integral_mono ((hi v).sub (hi u))
    (((side_integrable hs.toSecondMoments j).div_const t).const_mul _)
    (fun x => hr.finite ht x hu hv)

#print axioms Rays.finite_average

end Shift

end
end Landau.Sharp
