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

namespace TriGauss

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Point := Space 3

/-- The centered Gaussian density with covariance matrix `P`, translated by `Y`. -/
def normal (P : Mat) (Y X : Point) : ℝ :=
  gauss 1 (0 : Point) / Real.sqrt P.det *
    Real.exp (-(vdot (X-Y) (P⁻¹ *ᵥ (X-Y)))/2)

/-- The precision-weighted displacement from the Gaussian mean. -/
def score (P : Mat) (Y X : Point) : Point := P⁻¹ *ᵥ (X-Y)

end TriGauss
end
end Landau.Sharp
