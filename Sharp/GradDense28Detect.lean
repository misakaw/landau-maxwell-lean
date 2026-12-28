module
public import Sharp.Poly28Operator
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false

namespace Dual

variable {d : ℕ}

/-- Polynomial divergence cancellation extends to every smooth compactly supported
scalar test function, for vector fields with all coordinatewise exponential moments. -/
def Detect (μ : Measure (Space d)) : Prop :=
  ∀ H : Space d → Space d,
    (∀ i : Fin d, AEStronglyMeasurable (fun v => H v i) μ) →
    (∀ i : Fin d, ∀ a : ℝ,
      Integrable (fun v => |H v i| * Real.exp (a * ‖v‖)) μ) →
    (∀ (n : ℕ) (f : Space d → ℝ), Poly n f →
      (∫ v, ∑ i, H v i * D i f v ∂μ) = 0) →
    ∀ f : Space d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ v, ∑ i, H v i * D i f v ∂μ) = 0

end Dual
end
end Landau.Sharp
