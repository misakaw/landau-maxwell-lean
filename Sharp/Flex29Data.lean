module
public import Landau.Gaussian
public import Landau.TensorCost
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Flex
variable {d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ


/-- The centered Gaussian density with covariance matrix `P`, translated by `Y`. -/
def normal (P : Mat d) (Y X : Space d) : ℝ :=
  gauss 1 (0 : Space d) / Real.sqrt P.det *
    Real.exp (-(vdot (X-Y) (P⁻¹ *ᵥ (X-Y)))/2)

/-- The precision-weighted displacement from the Gaussian mean. -/
def score (P : Mat d) (Y X : Space d) : Space d := P⁻¹ *ᵥ (X-Y)

end Flex
end
end Landau.Sharp
