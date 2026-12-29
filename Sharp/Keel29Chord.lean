module
public import Sharp.Keel29Price
public import Sharp.Arch29Upper
public import Sharp.Trace29Chord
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
open Arch (raw units raw_upper raw_floor)

def low (d : ℕ) (T δ ξ : ℝ) := bandClock d (amount T δ ξ) (time ξ)
def high (d : ℕ) (T δ ξ : ℝ) := cap d (amount T δ ξ) (time ξ)

def secant (l u : ℝ) (Q : Mat d) :=
  (l*u)⁻¹ • ((l+u) • (1 : Mat d) - Q)

/-- Affine in the unnormalized path covariance, with coefficients
depending only on the time, dimension and hot diffusivity. -/
def kernel (m : Mesh d T) (k : Fin d) (δ ξ : ℝ) (w : m.Words) :=
  changeCov (units k (amount T δ ξ) (time ξ))
    (secant (low d T δ ξ) (high d T δ ξ) (raw m k w δ ξ))

theorem inv_le (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10)
    (m : Mesh d T) (k : Fin d) (w : m.Words) :
    (Arch.spread m k w δ ξ)⁻¹ ≤ kernel m k δ ξ w := by
  obtain ⟨hl, hu⟩ := Arch.widths hd hT hδ hξ hy
  have h₀ := raw_floor m k w hd hT hδ hξ hy
  have hp : (raw m k w δ ξ).PosDef := by
    have hi := Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp h₀)
      (Matrix.PosDef.one.smul hl)
    rwa [sub_add_cancel] at hi
  have he : (fun i => (scaleAt k T δ ξ i)⁻¹) = units k (amount T δ ξ) (time ξ) := by
    funext b
    simp [scaleAt,Arch.stretch]
  rw [kernel,← he]
  exact Trace29.changeCov_inv_le_chord _ _ _ _ _ hp hl hu (Arch.scaleAt_pos hd hT hδ hξ k)
    h₀ (raw_upper m k w hd hT hδ hξ) rfl

theorem path_bound (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc 0 (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10)
    (m : Mesh d T) (k : Fin d) (w : m.Words) (M x : Space d) :
    priceAt m k w δ ξ M x (Arch.spread m k w δ ξ)⁻¹ ≤
      priceAt m k w δ ξ M x (kernel m k δ ξ w) :=
  Trace29.gaussian_score_cost_mono _ _ _ _
    (Arch.spread_normalized m k w hd hT hδ hξ hy).1.inv
    (inv_le hd hT hδ hξ hy m k w) (change_symm m k w δ ξ M)

#print axioms inv_le
#print axioms path_bound

end Keel
end
end Landau.Sharp
