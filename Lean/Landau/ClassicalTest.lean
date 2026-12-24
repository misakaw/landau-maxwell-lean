module

public import Landau.Maxwellian
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# A criterion for constructing genuine weak solutions

Compact velocity tests make the collision integral absolutely convergent
by the second moment. The distributional time equation follows from
differentiation of the compact test pairings and continuity of the rate.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem TimeEquation.of_deriv {F G : ℝ → ℝ} (hc : ContinuousOn F (Ici 0))
    (hg : ContinuousOn G (Ici 0)) (hd : ∀ t : ℝ, 0 < t → HasDerivAt F (G t) t) :
    TimeEquation F G := by
  intro η hη
  let K := tsupport η
  have hk : IsCompact K := hη.compact
  have hp : K ⊆ Ici (0:ℝ) := hη.positive.trans Ioi_subset_Ici_self
  have hz (x : ℝ) (hx : x ∉ K) : η x = 0 :=
    by_contra fun h => hx (subset_tsupport _ (Function.mem_support.mpr h))
  have hz' (x : ℝ) (hx : x ∉ K) : weakIntegrand F G η x = 0 := by
    have he : deriv η x = 0 := by_contra fun h =>
      hx (tsupport_deriv_subset (subset_tsupport _ (Function.mem_support.mpr h)))
    simp [weakIntegrand,hz x hx,he]
  have hder (x : ℝ) : HasDerivAt (fun t => η t * F t) (weakIntegrand F G η x) x := by
    by_cases hx : x ∈ K
    · exact ((hη.smooth.differentiable (by simp) x).hasDerivAt).mul (hd x (hη.positive hx))
    rw [hz' x hx]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with t ht
    simp only [ht,Pi.zero_apply,zero_mul]
  have hi : Integrable (weakIntegrand F G η) :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((((hη.smooth.continuous_deriv (by simp)).continuousOn.mul (hc.mono hp)).add
        (hη.smooth.continuous.continuousOn.mul (hg.mono hp))).integrableOn_compact hk) hz'
  have hj : Integrable (fun t => η t * F t) :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((hη.smooth.continuous.continuousOn.mul (hc.mono hp)).integrableOn_compact hk)
      fun x hx => by rw [hz x hx,zero_mul]
  exact ⟨hi.integrableOn,(setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => hη.zero_outside hx)).trans
      (integral_eq_zero_of_hasDerivAt_of_integrable hder hi hj)⟩

variable {d : ℕ} {μ : Measure (Space d)} {φ : Space d → ℝ}

theorem compact_bdd_mul {f : Space d × Space d → ℝ} (hi : Integrable f (μ.prod μ))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => f p * φ p.1) (μ.prod μ) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ
  exact hi.mul_bdd (hφ.comp continuous_fst).aestronglyMeasurable
    (c := C) (ae_of_all _ fun p => hC p.1)

theorem Standard.diff_mem (h : Standard μ) (i : Fin d) :
    MemLp (fun p => p.1 i - p.2 i) 2 (μ.prod μ) := by
  let _ := h.prob
  exact ((h.velocity i).comp_measurePreserving measurePreserving_fst).sub
    ((h.velocity i).comp_measurePreserving measurePreserving_snd)

theorem Standard.tensor_integrable (h : Standard μ) (i j : Fin d) :
    Integrable (fun p => tensor (p.1-p.2) i j) (μ.prod μ) := by
  have ht : Integrable (fun p => r2 (p.1-p.2)) (μ.prod μ) :=
    integrable_finsetSum _ fun k _ => (h.diff_mem k).integrable_sq
  have hi : Integrable (fun p => if i = j then r2 (p.1-p.2) else 0) (μ.prod μ) := by
    by_cases he : i = j
    · simpa only [he,ite_true] using ht
    · simp only [he,ite_false]
      exact integrable_zero _ _ _
  exact (hi.sub ((h.diff_mem i).integrable_mul (h.diff_mem j))).div_const _

theorem Standard.collision_absolute (h : Standard μ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun p => collisionKernel φ p.1 p.2) (μ.prod μ) := by
  let _ := h.prob
  have hi (i : Fin d) : HasCompactSupport (D i φ) := hc.fderiv_apply ℝ _
  have he (i j : Fin d) := compact_bdd_mul (h.tensor_integrable i j)
    (smooth_D i (smooth_D j hφ)).continuous ((hi j).fderiv_apply ℝ (e i))
  have hg (i : Fin d) := compact_bdd_mul ((h.diff_mem i).integrable (by norm_num))
    (smooth_D i hφ).continuous (hi i)
  exact (integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => he i j))).sub
      ((integrable_finsetSum Finset.univ (fun i _ => hg i)).const_mul 2)

theorem Isotropic.collision (h : Isotropic μ) (hd : 2 ≤ d)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    collision μ φ = pairing μ (backward (fun _ => 1) φ) := by
  rw [h.collision_eq hd hφ (h.collision_absolute hφ hc),h.coeff hd]

end
end Landau.Velocity
