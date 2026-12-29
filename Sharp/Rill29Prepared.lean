module
public import Sharp.Rill29Motion
public import Sharp.Rill29Ties
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rill
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (clock damp cap)
open Arch (rewind cutoff time)
open Intrinsic (width instant speed distance baseVar entries variation)
variable {ξ r S l : ℝ}

variable (hd : 4 ≤ d) (hl : l ∈ Icc (0:ℝ) 1) (hξ : ξ ∈ Ioo (0:ℝ) 1)
  (hr : r ∈ Icc (0:ℝ) 1)

open Sill (Frame Data Ties Aligned Moves Prepared)


theorem smooth_profile (h : ∀ t ∈ Icc (0:ℝ) 1, 0 < cutoff d (t*S)) :
    Sill.Smooth (profile d S) := by
  have hsc : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 (fun u => u*S) t :=
    fun _ _ => contDiffAt_id.mul contDiffAt_const
  have hb : ContinuousOn (fun u => β d (u*S)) (Icc 0 1) :=
    fun t ht => (diffSpeed (hsc t ht) (h t ht)).continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun u => W d (u*S)) (Icc 0 1) :=
    fun t ht => (diffW (hsc t ht) (h t ht)).continuousAt.continuousWithinAt
  have hR : ContinuousOn (fun u => R d (u*S)) (Icc 0 1) :=
    fun t ht => (diffR (hsc t ht) (h t ht)).continuousAt.continuousWithinAt
  exact ⟨continuousOn_const,hb,(continuousOn_const.mul continuousOn_id).mul (hb.pow 2),
    continuousOn_const.mul hb,hb.pow 2,hR.div_const _,
    ((((hb.mul (hR.add hw)).mul continuousOn_id).mul continuousOn_const).sub hR).div_const _⟩

theorem ready {q : ℕ} (hd : 4 ≤ q+1) (hl : l ∈ Icc (0:ℝ) 1)
    (hξ : ξ ∈ Ioo (0:ℝ) 1) :
    Prepared q (profile (q+1) (Intrinsic.width (q+1) ξ)) (frame (q+1) l ξ) l ξ := by
  refine ⟨smooth_profile (fun _ ht => valid hd hξ ht),frame_initial _ _ _,
    fun _ ht => ties hd hl hξ ht,fun _ ht => aligned hd hl hξ ht,?_⟩
  intro t ht
  have hq : beta (q+1) = (q:ℝ)⁻¹ := by simp [beta,order]
  rw [← hq]
  exact motion hd hl hξ ht

#print axioms ready

end Rill
end
end Landau.Sharp
