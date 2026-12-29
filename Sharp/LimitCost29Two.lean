module
public import Sharp.LimitCost29Payment
public import Sharp.SplitHeat29WideRate
public import Sharp.SplitHeat29WideCloud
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
open BeamModel (beta)
open Vista (price mass bill travelTime)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d}
  {I s η ε : ℝ}
open Arch (signal signal_eq bounded_path signal_end)
open Digits.Vector.CoreFlame (wide)
open Vista (mass rateCap lead lead_sq factor spent)
variable {y f w P B : ℝ}

theorem collect_two {j : ℝ} (hy : y ∈ Icc (0:ℝ) (1/10)) (hw : 0 ≤ w)
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hv : v ∈ Icc (0:ℝ) (211/200))
    (hf : (1+j)*f^2 ≤ 1/(1-y)^2)
    (hδ : δ = (1+j)*y*w)
    (hB : B ≤ Vista.lead j v y*w)
    (h : P ≤ f*y*Real.sqrt (2*(2*1*Vista.mass j v w)) + B +
      Real.sqrt (spent δ*(2*rateCap j*Vista.mass j v w))) :
    P ≤ Flame.wideEnvelope y w := by
  have hj₀ := hj.1
  have hv₀ := hv.1
  have hm : 0 ≤ Vista.mass j v w := by unfold Vista.mass; positivity
  have hk : 0 ≤ rateCap j := by unfold rateCap; positivity
  have hr : 0 ≤ spent δ := by unfold spent; positivity
  apply Flame.wide_triple hy hw hj hv hf (le_refl (2)) (le_refl (rateCap j))
    (a:=f*y*Real.sqrt (2*(2*1*Vista.mass j v w))) (b:=Vista.lead j v y*w)
    (c:=Real.sqrt (spent δ*(2*rateCap j*Vista.mass j v w)))
  · rw [mul_pow,Real.sq_sqrt (by positivity),Vista.mass]
    exact le_of_eq (by ring)
  · rw [mul_pow,lead_sq hj hv₀ hy]
    exact le_rfl
  · rw [Real.sq_sqrt (by positivity),spent,Vista.mass,hδ]
    exact le_of_eq (by ring)
  linarith only [h,hB]

theorem two_fits (hu : Strip d T δ v) :
    priceAt d δ T v 2 0 + Rim.penalty d δ T v ≤ wide (scale T) v := by
  have hy := Rectangle.positive hu.time
  have hh : 8*v+10*scale T ≤ 1 := by linarith only [hu.hi]
  refine le_trans ?_ (Flame.wideEnvelope_bound hy.le hu.pos.le hh)
  rw [priceAt,add_zero,add_zero]
  exact collect_two ⟨hy.le,hu.short⟩ hu.pos.le (Ioc_subset_Icc_self (Rectangle.small hu.dim))
    (Ioc_subset_Icc_self (Vista.travelTime_range hu.time hu.short))
    (Vista.price_bound hu.dim hu.time (Ioc_subset_Icc_self hu.range)).2 hu.value
    (B:=bill d T v) le_rfl le_rfl

/-- The rate can depend on the strip parameters and the hot axis.
One rate and one pair of drift corrections work for all admissible
positive widths and all the cold vertices. -/
theorem of_variable_rate [NeZero d] (hd : 4 ≤ d)
    (hz : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∀ x, Beryl.Limit k x T δ)
    (hp : ∀ k : Fin d, ∀ T δ v, Strip d T δ v →
      ∃ a b I : ℝ, 0 ≤ a ∧ Bounded k T δ a b I ∧
        priceAt d δ T v I 0 + Rim.penalty d δ T v ≤ wide (scale T) v) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  apply Flame.wide_criterion hd
  intro m hm F hF k hk T v hu
  obtain ⟨a,b,I,ha,hb,hh⟩ := hp k T _ v hu
  exact (payment hF hu ha (hz k T _ v hu) hb).trans hh

theorem of_two [NeZero d] (hd : 4 ≤ d)
    (hz : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∀ x, Beryl.Limit k x T δ)
    (hp : ∀ k : Fin d, ∀ T δ v, Strip d T δ v → ∃ a b : ℝ, 0 ≤ a ∧
      ∀ i, i ≠ k → ∀ ξ ∈ Ioc 0 (scale T), amountAt k i T δ ξ a b ≤ 2) :
    allTimes d = (d:ℝ≥0∞)+1 := by
  refine of_variable_rate hd hz fun k T δ v hu => ?_
  obtain ⟨a,b,ha,hb⟩ := hp k T δ v hu
  exact ⟨a,b,2,ha,hb,two_fits hu⟩

#print axioms two_fits
#print axioms of_variable_rate
#print axioms of_two

end LimitCost
end
end Landau.Sharp
