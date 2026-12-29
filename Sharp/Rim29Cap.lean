module
public import Sharp.Rim29Motion
public import Sharp.Trace29SwayPhysical
public import Sharp.Vista29Mix
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}
open Sway (Track)
open scoped MatrixOrder
variable {O : Fin g.size → Mat d}

theorem bounded (hd : 4 ≤ d) (ht : 0 < T) (hy : scale T ≤ 1/10)
    (hδ : δ ∈ Icc (0:ℝ) (scale T)) (ha : ∀ b, |a b| ≤ δ)
    (hl : ∀ b, -(1-beta d)*δ ≤ a b) (hk : a k = 0) (hθ : θ ∈ Icc (0:ℝ) 1)
    (m : Mesh d T) (x : Space d) (j : Fin d) :
    (track m k x δ a).BoundedAt j 0 (Vista.rateCap (beta d)) (amplitude T k x) θ := by
  have hd' : 2 ≤ d := by omega
  have hs := around hd' ht ⟨hδ.1,hδ.2.trans hy⟩ ha hk hθ m x
  have hc := hs.self_of_nhds.proper.spd
  have hj := Rectangle.small hd
  obtain ⟨hu,hv⟩ := motion_eq hd' m k x δ a
  exact Trace29.Sway.Track.boundedAt_of_physical_paths (track m k x δ a) j k 0
    (amplitude T k x) T δ θ (fun _ => weight m.grid) (fun _ => drift d m.grid)
    (axes m k) (fun _ => a) θ hd ht hy hδ ⟨hj.1.le,by linarith [hj.2]⟩
    hθ hs hc (axes_orth hd' m k) (fun _ => weight_total m.grid)
    (fun _ => drift_total hd' m.grid) (fun _ i => (drift_bounds hd' m.grid i).1)
    (fun _ => hl) (fun _ => rfl) hu.le hv

#print axioms bounded

end Rim
end
end Landau.Sharp
