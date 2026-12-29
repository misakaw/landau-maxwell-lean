module
public import Sharp.LimitCost29Degree
public import Sharp.LimitCost29Criterion
public import Sharp.Moment29Pad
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

def fourth (k : Fin d) (x : Space d) (T δ ξ : ℝ) : Book d :=
  Moment.complete (Recursion.solution 4 k x T δ ξ 1)

/-- Two linear systems of degree four. Slots not needed in lower-degree
terms are evaluated at the homogeneous coordinate. -/
def amountAt (k i : Fin d) (T δ ξ a b : ℝ) :=
  ((d:ℝ)-order d*δ)*meanFormula k T δ ξ a b (fourth k (Keel.unit k) T δ ξ) +
  (order d*δ)*meanFormula k T δ ξ a b (fourth k (Keel.unit i) T δ ξ) +
  covFormula k T δ ξ a b (fourth k (Keel.unit k) T δ ξ)

theorem amount_eq (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (k i : Fin d) (a b : ℝ) :
    amountAt k i T δ ξ a b = corner k i T δ ξ a b := by
  have hm := (deg_mean k T δ ξ a b).mono (show 3 ≤ 4 by decide)
  have hc := deg_cov k T δ ξ a b
  unfold amountAt fourth corner
  rw [hm.complete_eq hd hT hδ hξ,hm.complete_eq hd hT hδ hξ,hc.complete_eq hd hT hδ hξ]

theorem test_iff (hu : Strip d T δ v) (hi : i ≠ k) :
    Hinge.SignTest k T δ a b (Keel.vertex k δ i) ↔
      ∀ ξ ∈ Ioc 0 (scale T), amountAt k i T δ ξ a b ≤ 5/4 := by
  have hr := Ioc_subset_Icc_self hu.range
  have hx : ∀ ξ ∈ Ioc 0 (scale T), ξ ∈ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨h.1,h.2.trans_lt (Hinge.scale_valid hu.time).2⟩
  constructor
  · intro ht ξ hξ
    let G := Flux.regular hu.time.le
    have hg : Arch.Small T G := ⟨Flux.regular_increasing hu.time,Flux.regular_fine _⟩
    let C : ∀ j, Word (G j).size (Pair d) := fun _ _ => (k,k)
    have hf := corner_limit hu.dim hu.time hr (hx ξ hξ) (hξ.2.trans hu.short) hg.2
      (u:=fun _ => ξ) tendsto_const_nhds k i hi a b C
    rw [amount_eq hu.dim hu.time hr (hx ξ hξ)]
    refine le_of_forall_pos_le_add fun ε he => le_of_tendsto hf ?_
    exact ht G hg (fun _ => ξ) ξ (fun _ => hξ) hξ tendsto_const_nhds C ε he
  intro ht
  apply sign_test hu hi
  intro ξ hξ
  rw [← amount_eq hu.dim hu.time hr (hx ξ hξ)]
  exact ht ξ hξ

theorem of_fourth [NeZero d] (hd : 4 ≤ d)
    (hz : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∀ x, Beryl.Limit k x T δ)
    (hp : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∃ a b : ℝ, 0 ≤ a ∧
      ∀ i, i ≠ k → ∀ ξ ∈ Ioc 0 (scale T), amountAt k i T δ ξ a b ≤ 5/4) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  refine Hinge.of_sign_test hd hz fun k T δ v hu => ?_
  obtain ⟨a,b,ha,h⟩ := hp k T δ v hu
  exact ⟨a,b,ha,fun i hi => (test_iff hu hi).mpr (h i hi)⟩

#print axioms amount_eq
#print axioms test_iff
#print axioms of_fourth

end LimitCost
end
end Landau.Sharp
