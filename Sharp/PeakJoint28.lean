module
public import Sharp.PeakConverge28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d] {x : Point m d} {τ : ℕ → ℝ} {X : ℕ → Point m d}

theorem approximate (hd : 2 ≤ d) (E : Experiment d) (hx : Approachable x)
    (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Cloud (Fin m) d, Standard A.start ∧ dist (code A) x < ε ∧
      dist (ScaledD (E.pathLaw A.start) t) (value x t) < ε := by
  obtain ⟨B,hs,hu⟩ := hx
  have h := convergence hd E hs hu ht (τ := fun _ => t) tendsto_const_nhds
  obtain ⟨n,hn,hv⟩ := ((hu.eventually (Metric.ball_mem_nhds x hε)).and
    (h.eventually (Metric.ball_mem_nhds _ hε))).exists
  exact ⟨B n,hs n,hn,hv⟩

omit [NeZero d] in
theorem close_seq {α : Type} [PseudoMetricSpace α] {u v : ℕ → α} {a : α}
    (hu : Tendsto u atTop (𝓝 a)) (hh : ∀ n, dist (v n) (u n) < 1/((n:ℝ)+1)) :
    Tendsto v atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat.add hu
  rw [add_zero] at hl
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_triangle (v n) (u n) a).trans (add_le_add_left (hh n).le _)) hl

/-- Joint continuity along all approachable configurations, with no
restriction on how quickly individual masses vanish. -/
theorem joint (hd : 2 ≤ d) (hx : ∀ n, Approachable (X n)) (ht : 0 < t)
    (hp : ∀ n, 0 < τ n) (hu : Tendsto X atTop (𝓝 x)) (hτ : Tendsto τ atTop (𝓝 t)) :
    Tendsto (fun n => value (X n) (τ n)) atTop (𝓝 (value x t)) := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  choose B hs hc hv using fun n =>
    approximate hd E (hx n) (hp n) (show 0 < 1/((n:ℝ)+1) by positivity)
  have hl := convergence hd E hs (close_seq hu hc) ht hτ
  exact close_seq hl (fun n => (dist_comm _ _).trans_lt (hv n))

#print axioms joint

end Peak

end
end Landau.Sharp
