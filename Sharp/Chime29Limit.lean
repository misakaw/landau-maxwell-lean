module
public import Sharp.Chime29Trial
public import Sharp.Chime29Physical
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open Glide Sway Dual.SplitHeat Landau.Velocity.Atom Landau.Angular
open Landau.Dynamics Landau.Velocity.Walk
variable [NeZero d] {ι : Type*} [Fintype ι] {J : Cloud ι d} {k : Fin d}
    {U : ι → ℝ → Hot.Form d} {T y f B c g I K v ε : ℝ}

/-- No convergence of scores or log densities is assumed. -/
structure Sequence (J : Cloud ι d) (k : Fin d) (T f y B c g I K v ε : ℝ) where
  trial : ℕ → Trial ι d
  control : ∀ᶠ n in atTop, (trial n).Controlled J.p k f y B c g I K v ε
  target : ∃ U, Hot.Laws U J k T ∧
    ∀ i, Endpoint (fun n => (trial n).packet y i) (tagFlow J i T) (U i T) 2

theorem Sequence.approx (hd : 2 ≤ d) (hs : Standard J.start)
    (ht : 0 < T) (hy : 0 < y) (he : 0 < ε) (A : Sequence J k T f y B c g I K v ε) :
    Approx J.p k f y (Hot.payment J k T) B c g I K v ε := by
  obtain ⟨U,hU,hA⟩ := A.target
  have hh := physical (A := fun i n => (A.trial n).packet y i) hd hs ht hU hA
  obtain ⟨n,hn,hq⟩ := (A.control.and
    (hh.eventually (lt_mem_nhds (sub_lt_self _ he)))).exists
  exact hn.approx hy hq.le

#print axioms Sequence.approx

end Chime
end
end Landau.Sharp
