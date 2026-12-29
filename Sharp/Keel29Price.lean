module
public import Sharp.Keel29Sum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Keel
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}
open scoped BigOperators

def residual (m : Mesh d T) (k : Fin d) (w : m.Words) (δ ξ : ℝ) (M : Space d) : Mat d :=
  Matrix.of fun a b => deriv (fun r => Arch.spread m k w δ r a b) ξ -
    (M a + M b)*Arch.spread m k w δ ξ a b

theorem change_symm (m : Mesh d T) (k : Fin d) (w : m.Words) (δ ξ : ℝ) (M : Space d) :
    (residual m k w δ ξ M).IsSymm := by
  ext a b
  have he : (fun r => Arch.spread m k w δ r b a) = (fun r => Arch.spread m k w δ r a b) :=
    funext fun r => (Arch.spread_symm m k w δ r).apply a b
  simp only [residual,Matrix.transpose_apply,Matrix.of_apply,he,
    (Arch.spread_symm m k w δ ξ).apply a b,add_comm (M b) (M a)]

def densityCost (A Γ : Mat d) (V : Space d) :=
  sq A V + Matrix.trace (Γ*A*Γ*A)/2

def priceAt (m : Mesh d T) (k : Fin d) (w : m.Words) (δ ξ : ℝ)
    (M x : Space d) (A : Mat d) :=
  densityCost A (residual m k w δ ξ M) (velocity m k w δ ξ M x)

def averaged (m : Mesh d T) (k : Fin d) (w : m.Words) (δ ξ : ℝ)
    (M D : Space d) (A : Mat d) :=
  (∑ b, D b*sq A (velocity m k w δ ξ M (unit b))) +
    Matrix.trace (residual m k w δ ξ M*A*residual m k w δ ξ M*A)/2

theorem price_sum (hs : Standard J.start) (hd : 4 ≤ d) (hT : 0 < T)
    (hg : Flux.increasing m.grid) (hξ : ξ ∈ Ioo (0:ℝ) 1) (hδ : δ ∈ Icc 0 (scale T))
    (k : Fin d) (w : m.Words) (M : Space d) (A : Mat d) :
    (∑ i, J.p i * priceAt m k w δ ξ M (J.z i) A) =
      averaged m k w δ ξ M (Velocity.diagonal J.start) A := by
  simp only [priceAt,densityCost,mul_add,Finset.sum_add_distrib]
  rw [velocity_sum hs hd hT hg hξ hδ,← Finset.sum_mul,J.total,one_mul]
  rfl

theorem rate_single (m : Mesh d T) (k : Fin d) (δ ξ : ℝ) (M x : Space d) :
    (Arch.track m k x δ M).rate ξ =
      𝔼 w : m.Words, priceAt m k w δ ξ M x (Arch.spread m k w δ ξ)⁻¹ :=
  Branch.uniform (fun w : m.Words => priceAt m k w δ ξ M x (Arch.spread m k w δ ξ)⁻¹)

#print axioms price_sum
#print axioms rate_single

end Keel
end
end Landau.Sharp
