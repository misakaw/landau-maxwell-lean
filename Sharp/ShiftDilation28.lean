module
public import Sharp.ShiftPolar28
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


variable [NeZero d] {j : Fin d} {ε : ℝ}

def Rays (μ : Measure (Space d)) (j : Fin d) (t ε : ℝ) : Prop :=
  ∀ (a : ℝ) (w : Space d), w j = 0 → r2 w ≤ 1 → ∀ z, 0 ≤ z →
    DifferentiableAt ℝ (branch μ j t a w) z ∧ deriv (branch μ j t a w) z ≤ ε * z

/-- The point label is varied while keeping the prescribed coefficient
of the linear equation fixed. The unperturbed label occurs at s = 1. -/
def dilation (μ : Measure (Space d)) (j : Fin d) (t : ℝ) (x : Space d) (s : ℝ) :=
  entropyAt (tagLaw μ (x j • e j + s • off j x) 1) t

theorem dilation_one (μ : Measure (Space d)) (j : Fin d) (t : ℝ) (x : Space d) :
    dilation μ j t x 1 = entropyAt (tagLaw μ x 1) t := by
  simp [dilation,off]

theorem Rays.dilation_bound (hr : Rays μ j t ε) (ht : 0 < t) (x : Space d) (hs : 0 ≤ s) :
    DifferentiableAt ℝ (dilation μ j t x) s ∧
    deriv (dilation μ j t x) s ≤ ε*s*(r2 (off j x)/t) := by
  let r := raySize j t x
  let f := branch μ j t (x j) (rayUnit (off j x))
  have hr₀ : 0 ≤ r := raySize_nonneg _ _ _
  obtain ⟨hd,hb⟩ := hr (x j) _ (rayUnit_axis j x) (rayUnit_sq _) (s*r) (mul_nonneg hs hr₀)
  have he : (fun a => f (a*r)) = dilation μ j t x := funext (branch_scale μ j ht x)
  have hf : HasDerivAt f (deriv f (s*r)) ((fun a => a*r) s) := hd.hasDerivAt
  have hc := hf.comp s ((hasDerivAt_id' s).mul_const r)
  change HasDerivAt (fun a => f (a*r)) (deriv f (s*r)*(1*r)) s at hc
  rw [he,one_mul] at hc
  refine ⟨hc.differentiableAt,?_⟩
  rw [hc.deriv,← raySize_sq j ht x]
  exact (mul_le_mul_of_nonneg_right hb hr₀).trans_eq (by dsimp only [r]; ring)

#print axioms Rays.dilation_bound

end Shift

end
end Landau.Sharp
