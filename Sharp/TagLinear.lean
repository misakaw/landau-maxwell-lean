module
public import Sharp.TagVariance
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {M N : ℝ → Fin d → ℝ} {c : ℝ → ℝ}

theorem tag_rhs_cont {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hM : ∀ i, Continuous (fun t => M t i))
    (hp : ∀ t, 0 ≤ t → IsProbabilityMeasure (ν t))
    (hc : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f →
      ContinuousOn (fun t => pairing (ν t) f) (Ici 0)) :
    ContinuousOn (fun t => pairing (ν t) (backward (M t) φ)) (Ici 0) := by
  have ha (i : Fin d) : Continuous (D i (D i φ)) :=
    (smooth_X (.inl i) (smooth_X (.inl i) hφ)).continuous
  have he (i : Fin d) : HasCompactSupport (D i (D i φ)) :=
    compact_X (.inl i) (compact_X (.inl i) hk)
  have hb := (smooth_backward 0 hφ).continuous
  have hd := compact_backward 0 hk
  have h := (continuousOn_finsetSum Finset.univ fun i _ =>
    (hM i).continuousOn.mul (hc _ (ha i) (he i))).add (hc _ hb hd)
  refine h.congr ?_
  intro t ht
  have := hp t ht
  have hi (i : Fin d) : Integrable (fun x => M t i * D i (D i φ) x) (ν t) :=
    ((ha i).integrable_of_hasCompactSupport (he i)).const_mul _
  dsimp only [pairing]
  simp_rw [fun x => backward_decompose (M t) x φ]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i))
    (hb.integrable_of_hasCompactSupport hd),integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul, Pi.add_apply, Pi.mul_apply]

def branchDerivative (M : ℝ → Fin d → ℝ) (ν : Curve d) : Prop :=
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ t : ℝ, 0 < t → HasDerivAt (fun s => pairing (ν s) φ)
      (pairing (ν t) (backward (M t) φ)) t

theorem tag_linear_of_deriv (h : LinearLaw M ν)
    (hc : Continuous c) (hz : c 0 = 0) (hpos : ∀ s, 0 < s → 0 < c s)
    (hN : ∀ i, Continuous (fun t => N t i)) (he : branchDerivative N (tagSmoothed ν c)) :
    LinearLaw N (tagSmoothed ν c) := by
  have hp : ∀ t, 0 ≤ t → IsProbabilityMeasure (tagSmoothed ν c t) := by
    intro t ht
    have := h.prob t ht
    unfold tagSmoothed
    split
    · next ht' => exact prob_logMix _ _ (hpos t ht')
    exact h.prob 0 le_rfl
  have hb := fun (φ : Space d → ℝ) (hφ : Continuous φ) (hk : HasCompactSupport φ) =>
    tag_smoothed_cont h hc hz hpos hφ hk
  refine ⟨h.dim,hp,?_,fun _ ht => tag_smoothed_bounded h hc hpos ht,hb,?_⟩
  · intro t ht
    have := h.prob t ht
    unfold tagSmoothed
    split
    · next ht' => exact (h.second t ht).mixed_moments 1 (hpos t ht')
    exact h.second 0 le_rfl
  intro φ hφ hk
  exact TimeEquation.of_deriv (hb _ hφ.continuous hk) (tag_rhs_cont hφ hk hN hp hb)
    (he _ hφ hk)

#print axioms tag_linear_of_deriv

end
end Landau.Sharp
