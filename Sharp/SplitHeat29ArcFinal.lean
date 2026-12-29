module
public import Sharp.SplitHeat29ArcExact
public import Sharp.SplitHeat29ArcStrip
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Arc
open Turn Two Landau.Velocity.Walk BeamModel Rectangle
variable {t s j c g a h z u k L : ℝ}
open Landau.Paper Landau.Paper.TwoBeamAudit

/-- For every positive time, every dimension, and every normalized weak
law whose initial transverse energy dominates the stated parabola. -/
theorem parabola (hd : 2 ≤ d) (hv : Weak ν) (hn : Normalized (ν 0))
    (ht : 0 < t) (ha : Wing.wide (ν 0) t) : ScaledD ν t ≤ (d:ℝ)+1 := by
  rcases le_total (1/10:ℝ) (scale t) with h|h
  · exact all_weak hd hv hn ht h
  exact Wing.all_weak hd hv hn ht (by linarith only [h]) ha

theorem far (hd : 2 ≤ d) (hv : Weak ν) (hn : Normalized (ν 0))
    (ht : 0 < t) (ha : ∀ w : Space d, r2 w = 1 →
      (d:ℝ)/320 ≤ Thin.transverse (ν 0) w) :
    ScaledD ν t ≤ (d:ℝ)+1 :=
  parabola hd hv hn ht (Wing.from_uniform ha)

/-- A dimension-dependent positive width around all lines suffices
for the full positive-time upper bound. -/
theorem near (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
      ∀ w : Space d, r2 w = 1 → Thin.transverse (ξ 0) w ≤ b →
        ∀ t : ℝ, 0 < t → ScaledD ξ t ≤ (d:ℝ)+1 := by
  obtain ⟨b,hb,h⟩ := Peak.Fixed.close hd
  refine ⟨b,hb,?_⟩
  intro ξ hv hn w hw he t ht
  rcases lt_or_ge (scale t) (1/10) with hs|hs
  · linarith only [h ξ hv hn w hw he t ⟨ht,short_time hs⟩,positive ht]
  exact all_weak hv.dim hv hn ht hs

/-- The same direction simultaneously witnesses every strict inequality
in the remaining interval, for an arbitrary initial orientation. -/
theorem failure (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) →
      ∀ t, 0 < t → (d:ℝ)+1 < ScaledD ξ t →
        ∃ w : Space d, r2 w = 1 ∧ thinSpot d b t (Thin.transverse (ξ 0) w) := by
  obtain ⟨b,hb,h⟩ := locate hd
  refine ⟨b,hb,?_⟩
  intro ξ hv hn t ht hx
  have hs : scale t < 1/10 := lt_of_not_ge fun hu => hx.not_ge (all_weak hv.dim hv hn ht hu)
  obtain ⟨ρ,i,w,hr,hm,hw,he,hy⟩ := Thin.axes hv.dim hv hn
  rw [← hy t ht] at hx
  exact ⟨w,hw,he.symm ▸ h ρ hr t ht hs hx i hm⟩

/-- The width is independent of the choice of realization. The test
allows arbitrary positive weights and imposes no bound on label size. -/
theorem finite_iff [NeZero d] (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ E : Experiment d,
      Twin.bestConstant d = (d:ℝ)+1 ↔ finiteTest E b := by
  have hd' : 2 ≤ d := by omega
  obtain ⟨b,hb,h⟩ := locate hd
  refine ⟨b,hb,?_⟩
  intro E
  constructor
  · intro hh m _ B hs _ _ t ht
    obtain ⟨hv,_⟩ := E.velocity_solution hs hd'
    exact (supremum_iff hd').mp hh.le _ hv t ht.1
  intro htest
  refine le_antisymm ((supremum_iff hd').mpr ?_) (Twin.proposition_eight hd').1
  intro ξ hv t ht
  by_contra! hx
  have hs : scale t < 1/10 := lt_of_not_ge fun hu => hx.not_ge (full_flow hd hv ht hu)
  obtain ⟨m,B,hm,hB,_,hy⟩ := atomic_violation_symmetric hd' E hv ht (by positivity) hx
  obtain ⟨hρ,he⟩ := E.velocity_solution hB hd'
  obtain ⟨i,hi⟩ := Small.min_exists hρ
  have he' := h _ hρ t ht hs hy i hi
  rw [he] at hi he'
  exact hy.not_ge (htest m hm B hB i hi t he')

/-- Equivalence for the original physical extended-real supremum. -/
theorem original_iff [NeZero d] (hd : 4 ≤ d) :
    ∃ b > (0:ℝ), ∀ E : Experiment d,
      allTimes d = (d:ℝ≥0∞)+1 ↔ finiteTest E b := by
  obtain ⟨b,hb,h⟩ := finite_iff hd
  exact ⟨b,hb,fun E => (real_iff_extended (d:=d) (by omega)).symm.trans (h E)⟩

#print axioms parabola
#print axioms near
#print axioms far
#print axioms failure
#print axioms finite_iff
#print axioms original_iff

end Arc

end SplitHeat
end Dual
end
end Landau.Sharp
