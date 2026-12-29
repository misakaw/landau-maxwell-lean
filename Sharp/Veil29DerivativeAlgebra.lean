module
public import Sharp.Veil29ScaledEnvelope
public import Sharp.Veil29ScaledJensen
@[expose] public section
namespace Landau.Sharp
open Finset
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Algebraic form of the derivative after combining the score velocity and
the posterior covariance with the square-root density derivative. -/
theorem weighted_root_derivative_eq_bracket
    {ι : Type*} [Fintype ι] (p delta n a : ι → ℝ) (b c : ℝ) :
    (∑ i, p i * (2 * delta i * n i * a i / c +
      delta i * n i * (n i ^ 2 - 1) * (b - a i) / c)) =
      ∑ i, p i * (delta i * n i / c *
        (a i * (3 - n i ^ 2) + b * (n i ^ 2 - 1))) := by
  apply Finset.sum_congr rfl
  intro i hi
  ring

end Veil29
end
end Landau.Sharp
