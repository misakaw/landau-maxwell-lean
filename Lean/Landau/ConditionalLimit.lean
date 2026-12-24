module

public import Landau.StochasticMixture
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

/-! Convergence in distribution given the starting atom. The law
of the limiting process is taken on the common realization space. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


open ProbabilityTheory

variable [NeZero d]

theorem rescaled_prob_limit (E : Experiment d) (μ : Measure (Space d)) (z : Space d)
    (ht : t ∈ Icc (0:ℝ) 1) :
    TendstoInMeasure E.P (fun h => E.path (localModel μ z h) t)
      (𝓝[>] (0:ℝ)) (E.path (localModel μ z 0) t) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  filter_upwards [local_limit E μ z (show 0 < ε^2*η by positivity)] with h hh
  have hu := hh t ht
  have hk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => r2_nonneg _)
    hu.1 (ε^2)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg ε)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg ε))
    (hk.trans_lt hu.2)
  intro w hw
  change ε ≤ dist (E.path (localModel μ z h) t w) (E.path (localModel μ z 0) t w) at hw
  rw [dist_eq_norm] at hw
  exact (pow_le_pow_left₀ hε.le hw 2).trans (norm_sq _)

theorem rescaled_weak_limit (E : Experiment d) (μ : Measure (Space d)) (z : Space d)
    (ht : t ∈ Icc (0:ℝ) 1) :
    TendstoInDistribution (fun h => E.path (localModel μ z h) t)
      (𝓝[>] (0:ℝ)) (E.path (localModel μ z 0) t) (fun _ => E.P) E.P :=
  (rescaled_prob_limit E μ z ht).tendstoInDistribution
    (fun _ => (E.path_meas _ _).aemeasurable)

namespace Cloud
variable {A : Cloud ι d} {E : Experiment d}

theorem JointScaling.weak_limit (he : JointScaling E A) (i : ι) :
    TendstoInDistribution (centered E A i) (𝓝[>] (0:ℝ))
      (E.path (localModel A.start (A.z i) 0) 1) (fun _ => atAtom E A i) E.P where
  forall_aemeasurable h := (centered_meas E A i h).aemeasurable
  aemeasurable_limit := (E.path_meas _ _).aemeasurable
  tendsto := by
    have ht := rescaled_weak_limit E A.start (A.z i) (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    refine ht.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Measure.toProbabilityMeasure_inj]
    exact (local_law E _ _ _).trans (he.evaluate (show 0 < h from hh) i).symm

end Cloud


end
end Landau.Velocity.Atom
