module
public import Sharp.ShiftDilation28
public import Sharp.ShiftControl28
public import Sharp.ShiftTransfer28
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


variable [NeZero d] {j : Fin d} {B ε : ℝ}

/-- Uniform controls are on the linear response to displacing the
starting velocity. The measure of initial velocities plays no role here. -/
def SmoothRays (μ : Measure (Space d)) (j : Fin d) (t B : ℝ) : Prop :=
  ∀ (a : ℝ) (w : Space d), w j = 0 → r2 w ≤ 1 →
    Control (branch μ j t a w) (deriv (branch μ j t a w))
      (deriv (deriv (branch μ j t a w))) B

omit [NeZero d] in
theorem Control.linear {H G A : ℝ → ℝ} (h : Control H G A B) (hr : 0 ≤ r) :
    |G r| ≤ B*r := by
  rcases hr.eq_or_lt with he|he
  · rw [← he,h.flat,abs_zero,mul_zero]
  obtain ⟨z,hz,hz'⟩ := secant h.velocity he
  rw [h.flat,sub_zero,sub_zero] at hz'
  rw [← hz',abs_mul,abs_of_pos he]
  exact mul_le_mul_of_nonneg_right (h.bend z hz.1.le) hr

theorem SmoothRays.dilation_deriv (hs : SmoothRays μ j t B) (ht : 0 < t)
    (x : Space d) (hz : 0 ≤ s) :
    DifferentiableAt ℝ (dilation μ j t x) s ∧
      |deriv (dilation μ j t x) s| ≤ B*s*(r2 (off j x)/t) := by
  let r := raySize j t x
  let f := branch μ j t (x j) (rayUnit (off j x))
  have hr₀ : 0 ≤ r := raySize_nonneg _ _ _
  have hb := hs (x j) _ (rayUnit_axis j x) (rayUnit_sq _)
  have he : (fun a => f (a*r)) = dilation μ j t x := funext (branch_scale μ j ht x)
  have hf : HasDerivAt f (deriv f (s*r)) ((fun a => a*r) s) := hb.growth _
  have hc := hf.comp s ((hasDerivAt_id' s).mul_const r)
  change HasDerivAt (fun a => f (a*r)) (deriv f (s*r)*(1*r)) s at hc
  rw [he,one_mul] at hc
  refine ⟨hc.differentiableAt,?_⟩
  rw [hc.deriv,← raySize_sq j ht x,abs_mul,abs_of_nonneg hr₀]
  exact (mul_le_mul_of_nonneg_right (hb.linear (mul_nonneg hz hr₀)) hr₀).trans_eq
    (by dsimp only [r]; ring)

def Increments (μ : Measure (Space d)) (j : Fin d) (t u R h η : ℝ) : Prop :=
  ∀ (a : ℝ) (w : Space d), w j = 0 → r2 w ≤ 1 → ∀ z ∈ Icc u R,
    branch μ j t a w (z+h) - branch μ j t a w z < η

theorem smooth_transfer (hB : 0 < B) (hε : 0 < ε) :
    ∃ u R h η : ℝ, 0 < u ∧ u ≤ R ∧ 0 < h ∧ 0 < η ∧
      ∀ (μ : Measure (Space d)) (j : Fin d) (t : ℝ), SmoothRays μ j t B →
        Increments μ j t u R h η → Rays μ j t ε := by
  obtain ⟨u,R,h,η,hu,hr,hh,hη,hw⟩ := witness hB hε
  refine ⟨u,R,h,η,hu,hr,hh,hη,?_⟩
  intro μ j t hc hi a w h₀ h₁ z hz
  have hg := hc a w h₀ h₁
  refine ⟨(hg.growth z).differentiableAt,le_of_not_gt fun he => ?_⟩
  obtain ⟨p,hp,hv⟩ := hw _ _ _ hg z hz he
  exact hv.not_gt (hi a w h₀ h₁ _ hp)

#print axioms smooth_transfer
#print axioms SmoothRays.dilation_deriv

end Shift

end
end Landau.Sharp
