module

public import SemanticAudit.PDE
public import SemanticAudit.Compact

@[expose] public section

/-! Only strictly positive times are needed for the derivative of the pairings. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau.Velocity

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- Extend the library's compact test argument to rates that can diverge at zero.
Only their behaviour on the support of the time test occurs in this argument. -/
theorem tests_from_positive {F G : ℝ → ℝ} (hf : ContinuousOn F (Ici 0))
    (hg : ContinuousOn G (Ioi 0)) (hd : ∀ t : ℝ, 0 < t → HasDerivAt F (G t) t) :
    TimeEquation F G := by
  intro η hη
  let K := tsupport η
  have hk : IsCompact K := hη.compact
  have hp : K ⊆ Ioi (0:ℝ) := hη.positive
  have hp' := hp.trans Ioi_subset_Ici_self
  have hzero (x : ℝ) (hx : x ∉ K) : η x = 0 :=
    by_contra fun h => hx (subset_tsupport _ (Function.mem_support.mpr h))
  have hz (x : ℝ) (hx : x ∉ K) : weakIntegrand F G η x = 0 := by
    have he : deriv η x = 0 := by_contra fun h =>
      hx (tsupport_deriv_subset (subset_tsupport _ (Function.mem_support.mpr h)))
    simp [weakIntegrand,hzero x hx,he]
  have hder (x : ℝ) : HasDerivAt (fun t => η t * F t) (weakIntegrand F G η x) x := by
    by_cases hx : x ∈ K
    · exact ((hη.smooth.differentiable (by simp) x).hasDerivAt).mul (hd x (hp hx))
    rw [hz x hx]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with t ht
    simp only [ht,Pi.zero_apply,zero_mul]
  have hi : Integrable (weakIntegrand F G η) :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((((hη.smooth.continuous_deriv (by simp)).continuousOn.mul (hf.mono hp')).add
        (hη.smooth.continuous.continuousOn.mul (hg.mono hp))).integrableOn_compact hk) hz
  have hj : Integrable (fun t => η t * F t) :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((hη.smooth.continuous.continuousOn.mul (hf.mono hp')).integrableOn_compact hk)
      fun x hx => by rw [hzero x hx,zero_mul]
  exact ⟨hi.integrableOn,(setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => hη.zero_outside hx)).trans
      (integral_eq_zero_of_hasDerivAt_of_integrable hder hi hj)⟩

variable {u : ℝ → V d → ℝ} {φ : V d → ℝ}

theorem CauchyPDE.jointly (hp : CauchyPDE f u f₀) :
    AEMeasurable (fun p : ℝ × V d => f p.1 p.2)
      (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set (V d)))) := by
  change AEMeasurable (Function.uncurry f)
    ((volume.prod volume).restrict (Ici (0 : ℝ) ×ˢ (univ : Set (V d))))
  rw [← Measure.restrict_prod_eq_prod_univ, ← restrict_Ioi_eq_restrict_Ici,
    Measure.restrict_prod_eq_prod_univ]
  exact hp.value_cont.aemeasurable (measurableSet_Ioi.prod MeasurableSet.univ)

theorem CauchyPDE.pair_cont (hp : CauchyPDE f u f₀) (hφ : Continuous φ)
    (hc : HasCompactSupport φ)
    (ht : ∀ t, 0 < t → HasDerivAt (fun s => pairing (f s) φ) (pairing (u t) φ) t) :
    ContinuousOn (fun t => pairing (f t) φ) (Ici 0) := by
  intro t h
  rcases (show 0 ≤ t from h).eq_or_lt with rfl | hx
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    have he : pairing (f 0) φ = pairing f₀ φ :=
      integral_congr_ae (hp.initial.mul (EventuallyEq.refl _ _))
    change Tendsto _ _ (𝓝 (pairing (f 0) φ))
    rw [he]
    exact hp.trace _ hφ hc
  · exact (ht t hx).continuousAt.continuousWithinAt

end
end Article
