module
public import Sharp.Flux29Even
public import Sharp.Flux29Floor
public import Sharp.Branch29Finish
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flux
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Readout Grid)
open Stage Roll
open Chord (driftWidth)
variable {μ : Measure (Space d)} {T r t h s m : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {f : Space d → ℝ}
open Flex (Mat)
open scoped Matrix MatrixOrder
variable {A Q : Mat d} {X : State d} {g : Grid T}

theorem path_floor (hd : 2 ≤ d) (hμ : Standard μ) (hg : increasing g) (k : Fin d) (x : Space d)
    (w : (mesh μ g).Words) (hi : i ≤ g.size) :
    fisherClock d (g.time i) • (1 : Mat d) ≤ ((mesh μ g).path k x w i).1.Q := by
  induction i with
  | zero =>
    rw [g.first,fisherClock_zero,zero_smul]
    exact le_rfl
  | succ i ih =>
    have hn := ih (Nat.le_of_succ_le hi)
    rw [← g.shift i]
    unfold Branch.Mesh.path
    rw [Branch.succ _ _ _ (show i < (mesh μ g).grid.size from hi)]
    exact step_floor hd hμ (hg i hi) hn k _

theorem inverse_cap (hd : 2 ≤ d) (hμ : Standard μ) (ht : 0 < T)
    (hg : increasing g) (k : Fin d) (x : Space d)
    (j : Fin ((mesh μ g).packet k x).size) (b : Fin d) :
    (((mesh μ g).packet k x).Q j)⁻¹ b b ≤ 1/fisherClock d T := by
  let w := Branch.enumerate (mesh μ g).Words j
  have hv := path_floor hd hμ hg k x w (i:=g.size) le_rfl
  rw [g.last] at hv
  have hp : (((mesh μ g).packet k x).Q j).PosDef := by
    have hu : (fisherClock d T • (1 : Mat d)).PosDef :=
      Matrix.PosDef.one.smul (base_pos hd ht)
    have hb : fisherClock d T • (1 : Mat d) ≤ ((mesh μ g).packet k x).Q j := hv
    have hh := Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hb) hu
    rwa [sub_add_cancel] at hh
  exact Trace29.inverse_entry_le_of_floor _ _ b hp (base_pos hd ht) hv

/-- No spectral model or limiting score regularity is assumed as an
input. Only a positive terminal time and refinement are needed. -/
theorem delivers (hd : 2 ≤ d) (hμ : Standard μ) (ht : 0 < T) (k : Fin d) (x : Space d)
    {G : ℕ → Grid T} (hg : ∀ᶠ j in atTop, increasing (G j)) (hm : March.Fine G) :
    March.Delivers (fun j => (mesh μ (G j)).packet k x)
      (Measure.dirac x) (prescribed μ) k (Hot.arm k x) T := by
  obtain ⟨r,hr,hx⟩ := limits k x (6*(d:ℝ)+4)
  refine Branch.delivers (fun j => mesh μ (G j)) k x hd ht hx ?_ hm
    (one_div_nonneg.mpr (base_pos hd ht).le) ?_
  · filter_upwards [hg,hm 1 zero_lt_one] with j hj hs
    exact suitable hd hμ hr (fun i hi => ⟨hj _ hi,(hs _ hi).le⟩)
  exact hg.mono fun j hj => inverse_cap hd hμ ht hj k x

#print axioms path_floor
#print axioms inverse_cap
#print axioms delivers

end Flux
end
end Landau.Sharp
