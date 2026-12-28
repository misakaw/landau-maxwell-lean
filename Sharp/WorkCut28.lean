module
public import Sharp.TagRegular
public import Sharp.TagBalance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Work

variable {M : ℝ → Fin d → ℝ}


variable {f : Space d → ℝ} {C K : ℝ}

theorem cut_estimate [IsProbabilityMeasure μ] (hm : SecondMoments μ) (n : ℕ)
    (hk : (∫ x, r2 x ∂μ) ≤ K) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C) :
    dist (pairing μ f) (pairing μ (fun x => cut n x * f x)) ≤ Velocity.scale n * C * K := by
  have hi := bounded_integrable μ hf hb
  have hj := bounded_integrable (f := fun x => cut n x*f x) (C := C) μ
    ((smooth_cut n).continuous.mul hf) (fun x => by
      rw [norm_mul,Real.norm_eq_abs (cut n x),abs_of_nonneg (show 0 ≤ cut n x from bump.nonneg)]
      exact (mul_le_of_le_one_left (norm_nonneg _) bump.le_one).trans (hb x))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (mul_nonneg (scale_pos n).le hC))
  dsimp only [pairing]
  rw [dist_eq_norm,← integral_sub hi hj,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hm.total.integrable.const_mul _)
  refine ae_of_all _ fun x => ?_
  rw [show f x-cut n x*f x = (1-cut n x)*f x by ring,norm_mul]
  calc
    _ ≤ (Velocity.scale n * r2 x) * C :=
      mul_le_mul (one_sub_cut n x) (hb x) (norm_nonneg _)
        (mul_nonneg (scale_pos n).le (r2_nonneg x))
    _ = _ := by ring

theorem bounded_pairing (hv : LinearLaw M ν) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ C)
    (ht : 0 < t) : ContinuousAt (fun a => pairing (ν a) f) t := by
  obtain ⟨K,hK⟩ := hv.bounded (t+1) (by linarith)
  have hu : TendstoUniformlyOn (fun n a => pairing (ν a) (fun x => cut n x * f x))
      (fun a => pairing (ν a) f) atTop (Icc 0 (t+1)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hz : Tendsto (fun n => Velocity.scale n * C * K) atTop (𝓝 0) := by
      simpa using (scale_tendsto.mul_const C).mul_const K
    filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn a ha
    let _ := hv.prob a ha.1
    exact (cut_estimate (hv.second a ha.1) n (hK a ha) hf hb).trans_lt hn
  have hc := hu.continuousOn (Eventually.of_forall fun n =>
    (hv.cont _ ((smooth_cut n).continuous.mul hf) (cut_compact n).mul_right).mono
      (Icc_subset_Ici_self)).frequently
  exact hc.continuousAt (Icc_mem_nhds ht (by linarith))

#print axioms bounded_pairing

end Work

end
end Landau.Sharp
