module
public import Sharp.Flux29End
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
variable [NeZero d] {ι : Type*} [Fintype ι] {J : Cloud ι d}
  {W : ι → ℝ → Hot.Form d} {G : ℕ → Grid T}

def cost (J : Cloud ι d) (k : Fin d) (g : Grid T) : ℝ :=
  ∑ i, J.p i * ((mesh J.start g).packet k (J.z i)).cost k

theorem tag (hd : 2 ≤ d) (hs : Standard J.start) (ht : 0 < T) (k : Fin d)
    (hg : ∀ᶠ j in atTop, increasing (G j)) (hm : March.Fine G) (i : ι) :
    March.Delivers (fun j => (mesh J.start (G j)).packet k (J.z i))
      (tagFlow J i 0) (prescribed J.start) k (Hot.arm k (J.z i)) T := by
  have he : tagFlow J i 0 = Measure.dirac (J.z i) := System.curve_zero _ _
  rw [he]
  exact delivers hd hs ht k (J.z i) hg hm

theorem endpoint (hd : 2 ≤ d) (hs : Standard J.start) (ht : 0 < T)
    (hg : ∀ᶠ j in atTop, increasing (G j)) (hm : March.Fine G)
    (hw : Hot.Laws W J k T) (i : ι) :
    Chime.Endpoint (fun j => (mesh J.start (G j)).packet k (J.z i))
      (tagFlow J i T) (W i T) 2 :=
  (tag hd hs ht k hg hm i).endpoint ((rich hd hs).law _) (hw i).eqn
    (fun j => (prescribed_cont _ j).continuousOn) ht.le

/-- Convergence of the signed score action along arbitrary refining grids. -/
theorem payment (hd : 2 ≤ d) (hs : Standard J.start) (ht : 0 < T) (k : Fin d)
    (hg : ∀ᶠ j in atTop, increasing (G j)) (hm : March.Fine G) :
    Tendsto (fun j => cost J k (G j)) atTop (𝓝 (Hot.payment J k T)) := by
  obtain ⟨W,hw⟩ := Hot.laws hd hs ht k
  exact Chime.physical (A:=fun i j => (mesh J.start (G j)).packet k (J.z i))
    hd hs ht hw (endpoint hd hs ht hg hm hw)

theorem regular_payment (hd : 2 ≤ d) (hs : Standard J.start) (ht : 0 < T) (k : Fin d) :
    Tendsto (fun n => cost J k (regular ht.le n)) atTop (𝓝 (Hot.payment J k T)) :=
  payment hd hs ht k (Eventually.of_forall (regular_increasing ht)) (regular_fine ht.le)

#print axioms endpoint
#print axioms payment
#print axioms regular_payment

end Flux
end
end Landau.Sharp
