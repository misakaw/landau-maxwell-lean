module
public import Sharp.PeakLaw28
public import Landau.AtomMatrix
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


variable [NeZero d] {x : Point m d} {u : ℕ → Point m d} {φ : Space d → ℝ}

@[fun_prop] theorem data_cont (t : ℝ) : Continuous (fun x : Point m d => data x t) := by
  refine continuous_pi fun i => ?_
  simp only [data]
  split <;> fun_prop

theorem source_limit (hu : Tendsto u atTop (𝓝 x)) (t : ℝ) {k : Fin m} (hp : 0 < x.1 k)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (source (u n) t k) φ) atTop (𝓝 (pairing (source x t k) φ)) := by
  have hl : Continuous (Moving.label (0:Fin d) t) := by
    refine continuous_pi fun i => ?_
    simp only [Moving.label]
    split <;> fun_prop
  exact Moving.terminal_limit 0 tendsto_const_nhds (hl.continuousAt.tendsto.comp (label_limit hu hp))
    ((data_cont t).continuousAt.tendsto.comp hu) hφ hc

theorem pair_eq (x : Point m d) (t : ℝ) (k : Fin m) (hφ : Continuous φ) :
    pairing (branch x t k) φ =
      pairing (source x t k) (φ ∘ fromAtom (Moving.frame 0) (label x k) t) := by
  rw [pairing,branch,integral_map (fromAtom_smooth _ _ _).continuous.measurable.aemeasurable
    hφ.aestronglyMeasurable]
  rfl

/-- No lower bound on the mass is needed away from the limiting label. -/
theorem branch_limit (hu : Tendsto u atTop (𝓝 x)) (ht : 0 < t) {k : Fin m} (hp : 0 < x.1 k)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (branch (u n) t k) φ) atTop (𝓝 (pairing (branch x t k) φ)) := by
  let F := fun v : Space d => φ ∘ fromAtom (Moving.frame (0:Fin d)) v t
  have hF (v : Space d) : Continuous (F v) := hφ.comp (fromAtom_smooth _ _ _).continuous
  have hK (v : Space d) : HasCompactSupport (F v) :=
    hc.comp_homeomorph (Atom.homeo (Moving.frame 0) v ht)
  simp only [pair_eq _ _ _ hφ]
  apply (source_limit hu t hp (hF (label x k)) (hK _)).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hφ)
    (ε/2) (by positivity)
  filter_upwards [(label_limit hu hp).eventually (Metric.ball_mem_nhds _ hδ)] with n hn
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,
    pairing,pairing,dist_eq_norm,← integral_sub
      ((hF (label x k)).integrable_of_hasCompactSupport (hK _))
      ((hF (label (u n) k)).integrable_of_hasCompactSupport (hK _))]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (integrable_const (ε/2)) ?_) ?_
  · refine ae_of_all _ fun v => ?_
    rw [← dist_eq_norm]
    apply le_of_lt (hd ?_)
    rw [fromAtom,fromAtom,dist_add_right,dist_comm]
    exact hn
  · simpa using (half_lt_self he)

#print axioms branch_limit

end Peak

end
end Landau.Sharp
