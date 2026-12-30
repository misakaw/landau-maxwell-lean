module
public import Sharp.Delta29Course
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Delta
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (Strip clock damp normFactor)
open Crate (radius)
variable {q : ℕ} {T t δ v j ξ : ℝ}

open Quarry (bill Param meanParts covParts)
open Sill (State hotScale coldScale)
open Splice (Path moments book hotSeed coldSeed)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {P : ι → State q} {Q : κ → State q} {W : ℝ → ι → ℝ} {V : ℝ → κ → ℝ}

/-- Upper estimate on the two signed moment curves, in the original
weights. The physical coefficient enclosure is isolated here. -/
theorem charge (hu : Strip (q+1) T δ v) (hξ : ξ ∈ Ioc 0 (scale T)) {p : Param}
    (hp : Market.Within p (6*beta (q+1)-1))
    (hh : Path q (Rill.profile (q+1) (Intrinsic.width (q+1) ξ)) hotSeed (moments P W 1 book))
    (hc : Path q (Rill.profile (q+1) (Intrinsic.width (q+1) ξ)) coldSeed (moments Q V 0 book)) :
    ((q:ℝ)+1-q*δ)*hotScale q T δ^2*bill p (moments P W 1 book 1) meanParts +
      (q*δ)*coldScale q T δ^2*bill p (moments Q V 0 book 1) meanParts +
        bill p (moments P W 1 book 1) covParts/2 ≤ 2 := by
  have hs := (Facet.rectangle hu hξ).1
  have hr : 0 < radius := by norm_num [radius]
  obtain ⟨ha,hb⟩ := Facet.weights hu
  have e := Market.terminal (Calm.center_bound hu.dim) (div_nonneg hs.1.le hr.le)
    ((div_le_one hr).mpr hs.2) (Rectangle.small hu.dim).1 hp
    (endpoint hu hξ (Splice.hot_course hh)) (endpoint hu hξ (Splice.cold_course hc)) ha hb
  rwa [Market.projected] at e

#print axioms charge

end Delta
end
end Landau.Sharp
