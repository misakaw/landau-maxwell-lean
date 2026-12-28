module
public import Sharp.WorkCut28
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

theorem average_change (hf : GaussTerm f) (hC : 0 ≤ C)
    (hd : ∀ v, ‖fderiv ℝ f v‖ ≤ C) [IsProbabilityMeasure μ]
    (hm : SecondMoments μ) (hk : (∫ v, r2 v ∂μ) ≤ K)
    (x y : Space d) (r s : ℝ) :
    dist (average μ r f x) (average μ s f y) ≤ C * (dist x y + ‖r-s‖ * (1+K)) := by
  unfold Velocity.average
  rw [dist_eq_norm,← integral_sub (hf.affine_integrable μ x r) (hf.affine_integrable μ y s)]
  have hi := integrable_weight hm
  have hu : Integrable (fun v => C * (dist x y + ‖r-s‖ * weight v)) μ :=
    ((integrable_const _).add (hi.const_mul _)).const_mul _
  refine (norm_integral_le_of_norm_le hu ?_).trans ?_
  · refine ae_of_all _ fun v => ?_
    have he := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => hf.smooth.differentiable (by simp) z)
      (fun z _ => hd z) (convex_univ : Convex ℝ (Set.univ : Set (Space d)))
      (mem_univ (y-s • v)) (mem_univ (x-r • v))
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [show (x-r • v) - (y-s • v) = (x-y) - (r-s) • v by rw [sub_smul]; abel,
      dist_eq_norm]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_weight _) (norm_nonneg _)
  · rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    apply mul_le_mul_of_nonneg_left _ hC
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [weight,integral_add (integrable_const _) hm.total.integrable,integral_const,
      probReal_univ,one_smul]
    exact add_le_add le_rfl hk

variable {τ σ : ℕ → ℝ} {u : ℕ → Space d} {x : Space d}

theorem average_limit (hv : LinearLaw M ν) (ht : 0 < t) (hf : GaussTerm f)
    (ha : Tendsto τ atTop (𝓝 t)) (hr : Tendsto σ atTop (𝓝 r))
    (hx : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => average (ν (τ n)) (σ n) f (u n)) atTop
      (𝓝 (average (ν t) r f x)) := by
  obtain ⟨B,_,hb⟩ := hf.bounded
  obtain ⟨C,hC,hd⟩ := hf.fderiv_bound
  obtain ⟨K,hK⟩ := hv.bounded (t+1) (by linarith)
  have hc : Continuous (fun y => f (x-r • y)) := hf.smooth.continuous.comp
    (show Continuous (fun y => x-r • y) by fun_prop)
  have hl := (bounded_pairing hv hc (C := B) (fun y => hb _) ht).tendsto.comp ha
  apply hl.congr_dist
  have hz : Tendsto (fun n => C * (dist x (u n) + ‖r-σ n‖ * (1+K))) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x)).dist hx).add
      (((tendsto_const_nhds (x := r)).sub hr).norm.mul_const (1+K))).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [ha.eventually (Icc_mem_nhds ht (lt_add_one t))] with n hn
  let _ := hv.prob _ hn.1
  exact average_change hf hC hd (hv.second _ hn.1) (hK _ hn) x (u n) r (σ n)

#print axioms average_limit

end Work

end
end Landau.Sharp
