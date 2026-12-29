module
public import Sharp.LimitCost29Corner
public import Sharp.Hinge29Criterion
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LimitCost
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Flex (Mat)
open Arch (units time amount)
open Keel (low high)
open Hinge (precision adjusted corrected split)
open scoped Matrix BigOperators
variable {T ξ δ a b v : ℝ} {k i j : Fin d} {x : Space d}
open Moment (Series Read Test Computes combine)
open Recursion (Index State mean velocity cov rate)

open March (Grid)
open Branch (Word)
open Roll (Pair Sign)
variable {G : ℕ → Grid T} {C : ∀ n, Word (G n).size (Pair d)}
    {u : ℕ → ℝ} {D : Space d} {g : Grid T}
open Vista (Strip)
open Landau.Paper Landau.Paper.TwoBeamAudit

/-- A sufficient deterministic estimate. Widths just above zero are
included. One pair of rates must work throughout the interval. -/
def Target (k : Fin d) (T δ : ℝ) :=
  ∃ a b : ℝ, 0 ≤ a ∧ ∀ i, i ≠ k → ∀ ξ ∈ Ioc 0 (scale T),
    corner k i T δ ξ a b ≤ 5/4

theorem sign_test (hu : Strip d T δ v) (hi : i ≠ k)
    (h : ∀ ξ ∈ Ioc 0 (scale T), corner k i T δ ξ a b ≤ 5/4) :
    Hinge.SignTest k T δ a b (Keel.vertex k δ i) := by
  intro G hg u ξ _ hξ ha C ε he
  have hξ' : ξ ∈ Ioo (0:ℝ) 1 := ⟨hξ.1,hξ.2.trans_lt (Hinge.scale_valid hu.time).2⟩
  have hf := corner_limit hu.dim hu.time (Ioc_subset_Icc_self hu.range)
    hξ' (hξ.2.trans hu.short) hg.2 ha k i hi a b C
  have hb : corner k i T δ ξ a b < 5/4+ε :=
    (h ξ hξ).trans_lt (lt_add_of_pos_right _ he)
  exact (hf.eventually (gt_mem_nhds hb)).mono fun _ hz => le_of_lt hz

theorem Target.corners (h : Target k T δ) (hu : Strip d T δ v) : Keel.Corners k T δ := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact Hinge.corners hu ha fun i hi => sign_test hu hi (hb i hi)

theorem of_limits [NeZero d] (hd : 4 ≤ d)
    (hi : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∀ x, Beryl.Limit k x T δ)
    (hp : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → Target k T δ) :
    allTimes d = (d:ℝ≥0∞)+1 :=
  Beryl.of_endpoints hd hi fun k T δ v hu => (hp k T δ v hu).corners hu

#print axioms sign_test
#print axioms Target.corners
#print axioms of_limits

end LimitCost
end
end Landau.Sharp
