module
public import Sharp.Arch29Shape
public import Sharp.Arch29Factor
public import Sharp.Arch29Evolve
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Arch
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
open Branch Stage Roll
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
variable (hd : 4 ≤ d) (hT : 0 < T) (hg : Flux.increasing m.grid)
  (hξ : ξ ∈ Ioo (0:ℝ) 1)
variable (hδ : δ ∈ Icc 0 (scale T))

include hd hT hξ

theorem heat_diff (m : Mesh d T) (k : Fin d) (δ : ℝ)
    (i : Fin m.grid.size) (b : Fin d) :
    ContDiffAt ℝ 1 (fun r => heat m k δ r i b) ξ := by
  have ht := time_diff hξ
  have ha := amount_diff T δ ξ
  have hf := τ_diff hd hT hξ (g:=m.grid) i.isLt
  have hi := τ_diff hd hT hξ (g:=m.grid) i.isLt.le
  by_cases hb : b=k <;>
    simp only [heat,physicalStepVariance,τ,pathHeatStep,pathDriftStep,hb,↓reduceIte] <;>
    fun_prop

include hg hδ

theorem spread_diff (k : Fin d) (w : m.Words) :
    Jet (spread m k w δ) ξ := by
  have he : Jet (raw m k w δ) ξ :=
    Jet.family (F:=tail m k w) (A:=heat m k δ)
      (tail_diff hd hT hg hξ k w) (heat_diff hd hT hξ m k δ)
  exact he.change (Z:=scaleAt k T δ) (scaleAt_diff hd hT hδ hξ k)

theorem point_diff (k : Fin d) (w : m.Words) (x : Space d) (a : Fin d) :
    ContDiffAt ℝ 1 (fun r => point m k w x δ r a) ξ := by
  have he := (orbit_diff hd hT hg hξ k w m.grid.size).mv (Z:=start T δ k x)
    (start_diff hd hT hδ hξ k x) a
  have ht := time_diff hξ
  simp only [point,Pi.add_apply,Sway.change_coord,output,Pi.smul_apply,smul_eq_mul]
  exact ((scaleAt_diff hd hT hδ hξ k a).mul (ht.neg.exp.mul he)).add
    (subtract_diff hd hξ T δ k x a)

#print axioms heat_diff
#print axioms spread_diff
#print axioms point_diff

end Arch
end
end Landau.Sharp
