module
public import Sharp.Arch29Smooth
public import Sharp.Arch29Lift
public import Sharp.Rim29Motion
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
variable {M : Space d}

theorem spread_symm (m : Mesh d T) (k : Fin d) (w : m.Words) (δ ξ : ℝ) :
    (spread m k w δ ξ).IsSymm := by
  apply Sway.change_symm
  change (raw m k w δ ξ)ᵀ = _
  simp only [raw,rotatedFamily,Matrix.transpose_sum,Trace29.rotatedDiag_symmetric]

/-- Changing the frame adjusts the residual velocities, never the prior,
the observation or the signed motion. -/
def track (m : Mesh d T) (k : Fin d) (x : Space d) (δ : ℝ) (M : Space d) :
    Track (Fintype.card m.Words) d :=
  lift (Rim.track m k x δ 0).w (Rim.track m k x δ 0).H M
    (fun r i => spread m k (Branch.enumerate m.Words i) δ r)
    (fun r i => point m k (Branch.enumerate m.Words i) x δ r)

theorem smooth (hd : 4 ≤ d) (hT : 0 < T) (hg : Flux.increasing m.grid)
    (hδ : δ ∈ Icc 0 (scale T)) (hξ : ξ ∈ Ioo (0:ℝ) 1) (hy : ξ ≤ 1/10)
    (k : Fin d) (x M : Space d) : (track m k x δ M).Smooth M ξ := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  unfold track
  refine lift_smooth _ _ ⟨collect_wt (m.finalNode k x),collect_tot (m.finalNode k x),?_⟩
    (fun _ _ => spread_symm _ _ _ _ _) ?_ ?_
  · exact fun _ => (spread_normalized _ _ _ hd hT hδ hξ hy).1
  · exact fun _ => spread_diff hd hT hg hξ hδ k _
  exact fun _ => point_diff hd hT hg hξ hδ k _ x

theorem bounded (hd : 4 ≤ d) (hT : 0 < T) (hg : Flux.increasing m.grid)
    (hδ : δ ∈ Icc 0 (scale T)) (hξ : ξ ∈ Ioo (0:ℝ) (1/10))
    (k : Fin d) (x M : Space d) :
    (track m k x δ M).BoundedAt k M 1 (Rim.amplitude T k x) ξ := by
  obtain ⟨hu,hv⟩ := Rim.motion_eq (by omega) m k x δ 0
  have he : ∀ r ∈ Ioo (0:ℝ) (1/10), r ∈ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨h.1,by linarith only [h.2]⟩
  refine ⟨?_,fun _ => (spread_normalized _ _ _ hd hT hδ (he ξ hξ) hξ.2.le).2,hu.le,hv⟩
  exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hξ) fun _ h =>
    smooth hd hT hg hδ (he _ h) h.2.le k x M

#print axioms smooth
#print axioms bounded

end Arch
end
end Landau.Sharp
