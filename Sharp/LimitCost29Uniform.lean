module
public import Sharp.LimitCost29Finite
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

/-- Vertex test with any common upper bound for the linear systems. -/
def Bounded (k : Fin d) (T δ a b I : ℝ) : Prop :=
  ∀ i, i ≠ k → ∀ ξ ∈ Ioc 0 (scale T), amountAt k i T δ ξ a b ≤ I

theorem vertex_eventually (hu : Strip d T δ v) (h : Bounded k T δ a b I) (hi : i ≠ k)
    (hg : Arch.Small T G) (hx : ∀ n, u n ∈ Ioc 0 (scale T)) (hξ : ξ ∈ Ioc 0 (scale T))
    (ht : Tendsto u atTop (𝓝 ξ)) (he : 0 < ε) :
    ∀ᶠ n in atTop, Keel.bound k (G n) δ (u n) (split k a b) (Keel.vertex k δ i) ≤ I+ε := by
  have hr := Ioc_subset_Icc_self hu.range
  have hh : ∀ r ∈ Ioc 0 (scale T), r ∈ Ioo (0:ℝ) 1 :=
    fun _ hu' => ⟨hu'.1,hu'.2.trans_lt (Hinge.scale_valid hu.time).2⟩
  choose c hc using fun n => Hinge.choose_cold k (G n) δ (u n) a b (Keel.vertex k δ i)
  have hf := corner_limit hu.dim hu.time hr (hh ξ hξ) (hξ.2.trans hu.short)
    hg.2 ht k i hi a b c
  have hl := h i hi ξ hξ
  rw [amount_eq hu.dim hu.time hr (hh ξ hξ)] at hl
  filter_upwards [hf.eventually (Iio_mem_nhds (hl.trans_lt (lt_add_of_pos_right _ he)))] with n hn
  rw [Hinge.bound_eq hu.dim hu.time hr (hh _ (hx n))]
  exact (hc n).trans (le_of_lt hn)

theorem cloud_eventually (hs : Standard J.start) (hu : Strip d T (diffusivity J.start k) v)
    (h : Bounded k T (diffusivity J.start k) a b I)
    (hg : Arch.Small T G) (hx : ∀ n, u n ∈ Ioc 0 (scale T)) (hξ : ξ ∈ Ioc 0 (scale T))
    (ht : Tendsto u atTop (𝓝 ξ)) (he : 0 < ε) :
    ∀ᶠ n in atTop, Arch.rate J k (G n) (split k a b) (u n) ≤ I+ε := by
  have hv (i : Fin d) : ∀ᶠ n in atTop, i ≠ k →
      Keel.bound k (G n) (diffusivity J.start k) (u n) (split k a b)
        (Keel.vertex k (diffusivity J.start k) i) ≤ I+ε := by
    by_cases hi : i=k
    · exact Eventually.of_forall fun n h' => (h' hi).elim
    exact (vertex_eventually hu h hi hg hx hξ ht he).mono fun _ hw _ => hw
  filter_upwards [eventually_all.mpr hv] with n hn
  have hd : 2 ≤ d := by have := hu.dim; omega
  exact (Keel.rate_le_bound hs hu (hg.1 n) (hx n) _).trans
    (Keel.total_le hd hs hu.range.1 (Keel.skeleton d (G n)) (u n) (split k a b) _ hn)

theorem uniform (hs : Standard J.start) (hu : Strip d T (diffusivity J.start k) v)
    (h : Bounded k T (diffusivity J.start k) a b I)
    (h₀ : s ∈ Ioc 0 (scale T)) (he : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ g : Grid T, Flux.Tiny η g → ∀ ξ ∈ Icc s (scale T),
      Arch.rate J k g (split k a b) ξ ≤ I+ε := by
  by_contra! hn
  let z (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < z n := by unfold z; positivity
  choose G hg u hu' hb using fun n => hn _ (hp n)
  obtain ⟨ξ,hξ,φ,hφ,hc⟩ := isCompact_Icc.tendsto_subseq hu'
  have hz : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : Arch.Small T (G ∘ φ) := Arch.small_of_tiny (hz.comp hφ.tendsto_atTop) fun n => hg (φ n)
  have hv := cloud_eventually (u:=u ∘ φ) hs hu h hi
    (fun n => ⟨h₀.1.trans_le (hu' (φ n)).1,(hu' (φ n)).2⟩)
    ⟨h₀.1.trans_le hξ.1,hξ.2⟩ hc he
  obtain ⟨n,hh⟩ := hv.exists
  exact (hb (φ n)).not_ge hh

#print axioms vertex_eventually
#print axioms uniform

end LimitCost
end
end Landau.Sharp
