module
public import Sharp.Pivot28Finish
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

/-- Envelope evaluated at σ = 1 - exp(-2t), λ = δ/σ. -/
def envelope (σ δ l : ℝ) :=
  (3/5+l)*Real.sqrt (σ*δ)+37*δ/20+
    Real.sqrt ((17/10+8*l/5+l^2)*σ*δ+5/4*l*δ)

theorem young_first (hx : 0 ≤ x) (hr : 0 ≤ r) :
    Real.sqrt (x*(2-x)*(x*r)) ≤ x*(1/4+2*r) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [sq_nonneg (x*(1/4-2*r)),show 0 ≤ x^3*r by positivity]

theorem young_second {q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) :
    Real.sqrt (r*q) ≤ r/15+15*q/4 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith only [sq_nonneg (r/15-15*q/4)]⟩

namespace Range

theorem ratio_bound (h : Range x r) {l : ℝ} (hl : l*(2-x) = r) :
    0 ≤ l ∧ l ≤ 51*r/100 := by
  have h₁ : 0 < 2-x := by linarith only [h.hi]
  have h₂ : 0 ≤ l := nonneg_of_mul_nonneg_left (hl.symm ▸ h.low : 0 ≤ l*(2-x)) h₁
  refine ⟨h₂,?_⟩
  nlinarith only [hl,h.hi,h₂]

theorem radicand_bound (h : Range x r) {l : ℝ}
    (hl : l*(2-x) = r) :
    (17/10+8*l/5+l^2)*(x*(2-x))*(x*r)+5/4*l*(x*r) ≤
      r*((17/5+8*r/5+51*r^2/100)*x^2+16/25*x*r) := by
  obtain ⟨h₀,h₁⟩ := h.ratio_bound hl
  have hx := h.pos.le
  have hr := h.low
  have h₂ : (17/10+8*l/5+l^2)*(2-x) ≤ 17/5+8*r/5+51*r^2/100 := by
    have hh := mul_le_mul_of_nonneg_right h₁ hr
    linear_combination (8/5+l)*hl + hh + (17/10)*hx
  have h₃ : 5/4*l ≤ 16/25*r := by linarith only [h₁,hr]
  linear_combination x^2*r*h₂ + x*r*h₃

theorem envelope_le (h : Range x r) {l : ℝ} (hl : l*(2-x) = r) :
    envelope (x*(2-x)) (x*r) l ≤ limit x r := by
  have hx := h.pos.le
  have hr := h.low
  obtain ⟨_,hl'⟩ := h.ratio_bound hl
  have h₁ := mul_le_mul (add_le_add (le_refl (3/5 : ℝ)) hl') (young_first hx hr)
    (Real.sqrt_nonneg _) (by positivity)
  have h₂ := (Real.sqrt_le_sqrt (h.radicand_bound hl)).trans (young_second hr (by positivity))
  unfold envelope limit
  refine (add_le_add (add_le_add h₁ (le_refl _)) h₂).trans ?_
  linarith only [show 0 ≤ x*r by positivity, show 0 ≤ x*r^2 by positivity,
    sq_nonneg x, show 0 ≤ x^2*r by positivity, show 0 ≤ x^2*r^2 by positivity]

end Range

#print axioms Range.envelope_le

end Prompt.Pivot

end Dual

end
end Landau.Sharp
