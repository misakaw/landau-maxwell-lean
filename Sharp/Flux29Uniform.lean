module
public import Sharp.Flux29Payment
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
  {ε δ P : ℝ}

def Tiny (δ : ℝ) (g : Grid T) := ∀ i, i < g.size → g.dt i ∈ Ioo (0:ℝ) δ

theorem Tiny.increasing {g : Grid T} (h : Tiny δ g) : increasing g :=
  fun i hi => (h i hi).1

theorem tiny_grid (ht : 0 < T) (hδ : 0 < δ) : ∃ g : Grid T, Tiny δ g := by
  obtain ⟨n,hn⟩ := (regular_fine ht.le δ hδ).exists
  exact ⟨regular ht.le n,fun i hi => ⟨regular_increasing ht n i hi,hn i hi⟩⟩

/-- The threshold is uniform in the choice of the finite partition
for this fixed cloud, time and coordinate. -/
theorem uniform (hd : 2 ≤ d) (hs : Standard J.start) (ht : 0 < T) (k : Fin d)
    (he : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ g : Grid T, Tiny δ g →
      |cost J k g - Hot.payment J k T| < ε := by
  by_contra! h
  let r := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have hn (n : ℕ) : 0 < r n := by unfold r; positivity
  choose G hg hbad using fun n => h _ (hn n)
  have hf : March.Fine G := by
    intro δ hδ
    have hl : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hl.eventually (Iio_mem_nhds hδ)] with n h'
    exact fun i hi => ((hg n i hi).2).trans h'
  have hp := payment hd hs ht k (Eventually.of_forall fun n => (hg n).increasing) hf
  obtain ⟨n,he'⟩ := (hp.eventually (Metric.ball_mem_nhds _ he)).exists
  rw [Real.dist_eq] at he'
  exact (hbad n).not_gt he'

/-- An equivalent family of finite Gaussian mixture inequalities for
the actual payment of an arbitrary standard tagged cloud. -/
theorem bound_iff (hd : 2 ≤ d) (hs : Standard J.start) (ht : 0 < T) (k : Fin d) (P : ℝ) :
    Hot.payment J k T ≤ P ↔
      ∀ ε, 0 < ε → ∃ g : Grid T, Tiny ε g ∧ cost J k g ≤ P+ε := by
  constructor
  · intro hb ε he
    obtain ⟨δ,hδ,h⟩ := uniform hd hs ht k he
    obtain ⟨g,hg⟩ := tiny_grid ht (lt_min hδ he)
    have hu : Tiny δ g := fun i hi =>
      ⟨(hg i hi).1,(lt_min_iff.mp (hg i hi).2).1⟩
    have hv : Tiny ε g := fun i hi =>
      ⟨(hg i hi).1,(lt_min_iff.mp (hg i hi).2).2⟩
    exact ⟨g,hv,by linarith only [(abs_lt.mp (h g hu)).2,hb]⟩
  intro h
  by_contra! hb
  let e := (Hot.payment J k T - P)/3
  have he : 0 < e := by unfold e; linarith
  obtain ⟨δ,hδ,h'⟩ := uniform hd hs ht k he
  obtain ⟨g,hg,hc⟩ := h _ (lt_min hδ he)
  have hu : Tiny δ g := fun i hi =>
    ⟨(hg i hi).1,(lt_min_iff.mp (hg i hi).2).1⟩
  have hs' := (abs_lt.mp (h' g hu)).1
  have hl := min_le_right δ e
  unfold e at hs' hc hl
  linarith only [hs',hc,hl,hb]

#print axioms uniform
#print axioms bound_iff

end Flux
end
end Landau.Sharp
