module
public import Sharp.Arch29Budget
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
open Vista (bill mass travelTime)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}

def Initial (J : Cloud ι d) (k : Fin d) (T v : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ s ∈ Ioc (0:ℝ) (scale T), ∀ η, 0 < η →
    ∃ g : Grid T, Flux.Tiny η g ∧ signal J k g s ≤ bill d T v + ε

def Rates (J : Cloud ι d) (k : Fin d) (T : ℝ) (M : Space d) : Prop :=
  ∀ s ∈ Ioc (0:ℝ) (scale T), ∀ ε, 0 < ε → ∃ η, 0 < η ∧
    ∀ g : Grid T, Flux.Tiny η g → ∀ ξ ∈ Icc s (scale T), rate J k g M ξ ≤ 5/4+ε

theorem split (ha : Initial J k T v) (hr : Rates J k T M) (hm : 0 ≤ M k) :
    Tests J k T v := by
  intro ε he
  obtain ⟨s,hs,h⟩ := ha ε he
  obtain ⟨η,hη,hb⟩ := hr s hs ε he
  obtain ⟨g,hg,hl⟩ := h _ (lt_min he hη)
  exact ⟨g,M,s,fun i hi => ⟨(hg i hi).1,(lt_min_iff.mp (hg i hi).2).1⟩,hm,hs,hl,
    hb g fun i hi => ⟨(hg i hi).1,(lt_min_iff.mp (hg i hi).2).2⟩⟩

def Small (T : ℝ) (G : ℕ → Grid T) :=
  (∀ n, Flux.increasing (G n)) ∧ March.Fine G

def AtPositive (J : Cloud ι d) (k : Fin d) (T : ℝ) (M : Space d) : Prop :=
  ∀ (G : ℕ → Grid T), Small T G → ∀ (u : ℕ → ℝ) (ξ : ℝ),
    (∀ n, u n ∈ Ioc 0 (scale T)) → ξ ∈ Ioc 0 (scale T) →
    Tendsto u atTop (𝓝 ξ) → ∀ ε, 0 < ε →
      ∀ᶠ n in atTop, rate J k (G n) M (u n) ≤ 5/4+ε

def AtZero (J : Cloud ι d) (k : Fin d) (T v : ℝ) : Prop :=
  ∀ (G : ℕ → Grid T), Small T G → ∀ u : ℕ → ℝ,
    (∀ n, u n ∈ Ioc 0 (scale T)) → Tendsto u atTop (𝓝 0) → ∀ ε, 0 < ε →
      ∀ᶠ n in atTop, signal J k (G n) (u n) ≤ bill d T v + ε

theorem small_of_tiny {G : ℕ → Grid T} {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0))
    (hg : ∀ n, Flux.Tiny (z n) (G n)) : Small T G := by
  refine ⟨fun n => (hg n).increasing, fun ε he => ?_⟩
  filter_upwards [hz.eventually (Iio_mem_nhds he)] with n hn
  exact fun i hi => (hg n i hi).2.trans hn

theorem AtPositive.rates (h : AtPositive J k T M) : Rates J k T M := by
  intro s hs ε he
  by_contra! hn
  let z (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < z n := by unfold z; positivity
  choose G hg u hu hb using fun n => hn _ (hp n)
  obtain ⟨ξ,hξ,φ,hφ,hc⟩ := isCompact_Icc.tendsto_subseq hu
  have hz : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : Small T (G ∘ φ) := small_of_tiny (hz.comp hφ.tendsto_atTop) fun n => hg (φ n)
  have hi' := h _ hi (u ∘ φ) ξ (fun n => ⟨hs.1.trans_le (hu (φ n)).1,(hu (φ n)).2⟩)
    ⟨hs.1.trans_le hξ.1,hξ.2⟩ hc ε he
  obtain ⟨n,hn⟩ := hi'.exists
  exact (hb (φ n)).not_ge hn

#print axioms split
#print axioms AtPositive.rates

end Arch
end
end Landau.Sharp
