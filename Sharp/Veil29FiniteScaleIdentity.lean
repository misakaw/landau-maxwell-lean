module
public import Sharp.Veil29DerivativeAlgebra
@[expose] public section
namespace Landau.Sharp
open Finset
noncomputable section
set_option autoImplicit false

namespace Veil29

/-- Finite-label expansion of the root-density score derivative. `p` is the
current posterior and `q` the terminal posterior. -/
theorem finite_scale_derivative_identity
    {n : ℕ} (p q w v delta : Fin n → ℝ) (x c : ℝ)
    (hc : c ≠ 0) (hw : ∀ i, w i ≠ 0) :
    (∑ i, p i *
      (2 * x * delta i / (w i)^3 +
        delta i / w i * ((x / w i)^2 - 1) *
          (-x / (w i)^2 + x / 2 *
            ((∑ j, p j / (w j)^2) + (∑ j, q j / (v j)^2))))) =
    ∑ i, p i * (delta i * (x / w i) / c *
      (c / (w i)^2 * (3 - (x / w i)^2) +
        (c / 2 * ((∑ j, p j / (w j)^2) + (∑ j, q j / (v j)^2)) *
          ((x / w i)^2 - 1)))) := by
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hc, hw]
  ring

end Veil29
end
end Landau.Sharp
