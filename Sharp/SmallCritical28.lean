module
public import Sharp.SmallWitness28
public import Sharp.SmallQuantitative28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Small

open Landau.Dynamics

variable [NeZero d] {E : Experiment d} {C c : ℝ} {i : Fin d}
  {τ : ℕ → ℝ} {ρ : ℕ → Measure (Space d)}

theorem Witness.cost (w : Witness E i C c τ ρ) (hd : 2 ≤ d) (hc : 0 ≤ c) :
    C ≤ order d + curveCap (c/relaxationRate d) := by
  have hl := tuned_limit hd (Eventually.of_forall w.standard) hc w.times w.ratio
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n => (w.excess n).le.trans ?_
  have := (w.standard n).prob
  obtain ⟨hv,he⟩ := E.velocity_solution (w.standard n) hd
  exact dissipation_le_tuned hv he (w.positive n) (w.minimum n)

theorem Witness.critical (w : Witness E i C c τ ρ) (hd : 2 ≤ d)
    (hC : (d:ℝ)+1 < C) (hc : 0 ≤ c) :
    0 < c ∧ c < 7/25 * relaxationRate d ∧
    120*(c/relaxationRate d)^3 + 114*(c/relaxationRate d)^2 - 5*(c/relaxationRate d) ≤ 10 := by
  have hh := hC.trans_le (w.cost hd hc)
  have h : 2 < curveCap (c/relaxationRate d) := by unfold order at hh; linarith only [hh]
  have hL := relaxationRate_pos hd
  have hp : 0 < c := by
    rcases hc.eq_or_lt with he | he
    · rw [← he,zero_div,curveCap_zero] at h; exact (lt_irrefl _ h).elim
    exact he
  refine ⟨hp,?_,?_⟩
  · by_contra! hn
    exact h.not_ge (curveCap_outside ((le_div_iff₀ hL).mpr hn)).le
  by_contra! hn
  exact h.not_ge (curveCap_lt (div_pos hp hL) hn).le

/-- Only a strictly positive finite ratio in this restricted range can
witness a failure of the sharp short-time limit. -/
def Obstruction (E : Experiment d) : Prop :=
  ∃ (i : Fin d) (C c : ℝ) (τ : ℕ → ℝ) (ρ : ℕ → Measure (Space d)),
    (d:ℝ)+1 < C ∧ 0 < c ∧ c < 7/25 * relaxationRate d ∧
    120*(c/relaxationRate d)^3 + 114*(c/relaxationRate d)^2 - 5*(c/relaxationRate d) ≤ 10 ∧
    Witness E i C c τ ρ

theorem short_limit_iff (E : Experiment d) (hd : 2 ≤ d) :
    Tendsto (scaledSupremum d) (𝓝[>] (0:ℝ)) (𝓝 ((d:ℝ)+1)) ↔ ¬ Obstruction E := by
  constructor
  · rintro h ⟨i,C,c,τ,ρ,hC,_,_,_,w⟩
    obtain ⟨n,hn⟩ := ((h.comp w.times).eventually (gt_mem_nhds hC)).exists
    exact (w.excess n).not_ge ((atomic_upper E hd (w.positive n) (w.standard n)).trans
      (le_of_lt hn))
  intro hn
  refine tendsto_order.mpr ⟨fun B hB =>
    eventually_lt_of_lt_liminf (hB.trans_le (supremum_bounds hd).short_time) (below hd),?_⟩
  intro B hB
  obtain ⟨C,hC,hCB⟩ := exists_between hB
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), scaledSupremum d t ≤ C := by
    by_contra hh
    have hf : ∃ᶠ t in 𝓝[>] (0:ℝ), C < scaledSupremum d t := by
      simpa only [Filter.Frequently,not_lt] using hh
    obtain ⟨i,c,hc,τ,ρ,w⟩ := witness_of_frequent E hd hC hf
    obtain ⟨hp,hr,hq⟩ := w.critical hd hC hc.1
    exact hn ⟨i,C,c,τ,ρ,hC,hp,hr,hq,w⟩
  exact hu.mono fun _ ht => ht.trans_lt hCB

#print axioms Witness.critical
#print axioms short_limit_iff

end Small

end
end Landau.Sharp
