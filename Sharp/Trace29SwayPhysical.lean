module
public import Sharp.Trace29SwayBridge

@[expose] public section
namespace Landau.Sharp.Trace29

open Set Filter Topology
open scoped BigOperators Matrix MatrixOrder
open Landau.Velocity
open Landau.Sharp.Sway

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway.Track

/-- Build the `BoundedAt` input from finite physical paths. Each component
covariance is the scaled sum of its rotated physical steps. -/
theorem boundedAt_of_physical_paths {m n d : ℕ}
    (R : Track m d) (j k : Fin d) (M : Space d) (L t δ θ : ℝ)
    (w l : Fin m → Fin n → ℝ) (O : Fin m → Fin n → Mat d)
    (a : Fin m → Fin d → ℝ) (x : ℝ)
    (hd : 4 ≤ d) (ht : 0 < t) (hy : Landau.Sharp.scale t ≤ 1 / 10)
    (hδ : δ ∈ Icc (0 : ℝ) (Landau.Sharp.scale t))
    (hj : 0 ≤ Dual.SplitHeat.BeamModel.beta d ∧ Dual.SplitHeat.BeamModel.beta d ≤ 1)
    (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (hSmooth : ∀ᶠ r in 𝓝 x, R.Smooth M r)
    (hC : ∀ i, (R.C x i).PosDef)
    (hO : ∀ i step, O i step * Matrix.transpose (O i step) = (1 : Mat d))
    (hw : ∀ i, ∑ step, w i step = Landau.Sharp.scale t)
    (hl : ∀ i, ∑ step, l i step = Chord.driftWidth d t)
    (hl0 : ∀ i step, 0 ≤ l i step)
    (ha : ∀ i b, -(1 - Dual.SplitHeat.BeamModel.beta d) * δ ≤ a i b)
    (hCpath : ∀ i, R.C x i = (Landau.Sharp.scale t ^ 2)⁻¹ •
      rotatedFamily (O i) (fun step b => physicalStepVariance k (w i step)
        (l i step) δ (Dual.SplitHeat.BeamModel.beta d) θ (a i) b))
    (hsecond : ∑ i, R.w i * (R.H i)^2 ≤ L)
    (hfourth : ∑ i, R.w i * (R.H i)^4 ≤ 3 * L ^ 2) :
    R.BoundedAt j M (40 / (39 * (1 + Dual.SplitHeat.BeamModel.beta d))) L x := by
  have hn : 0 < 1 + Dual.SplitHeat.BeamModel.beta d := by linarith [hj.1]
  apply boundedAt_of_scaled_path R j M L (Landau.Sharp.scale t)
    (1 + Dual.SplitHeat.BeamModel.beta d) x hSmooth hC ?_ hn
    (Landau.Sharp.Dual.SplitHeat.Rectangle.positive ht) hsecond hfourth
  intro i
  let v : Fin n → Fin d → ℝ := fun step b => physicalStepVariance k
    (w i step) (l i step) δ (Dual.SplitHeat.BeamModel.beta d) θ (a i) b
  have hfloor := physical_path_precision_floor (O i) k (w i) (l i) δ
    (Dual.SplitHeat.BeamModel.beta d) θ (a i) t hd ht hy hδ
    hj.1 hj.2 hθ.1 hθ.2 (hO i) (hw i) (hl i) (hl0 i) (ha i)
  refine ⟨rotatedFamily (O i) v, hCpath i, ?_⟩
  simpa [v] using hfloor

end Sway.Track

end Landau.Sharp.Trace29
end
