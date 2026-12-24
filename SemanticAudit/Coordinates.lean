module

public import SemanticAudit.Source
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-! Check the coordinate model against Euclidean space and its Lebesgue measure. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

/-- Standard Euclidean space, without the product-space choice of norm. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def frame (d : ℕ) : V d ≃L[ℝ] E d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

theorem length_sq_euclidean (x : V d) : ‖frame d x‖^2 = lengthSq x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [lengthSq, frame, ← pow_two]

theorem volume_euclidean (d : ℕ) :
    MeasurePreserving (frame d) volume volume ∧
    MeasurePreserving (frame d).symm volume volume :=
  ⟨PiLp.volume_preserving_toLp (Fin d), PiLp.volume_preserving_ofLp (Fin d)⟩

theorem integral_euclidean (h : V d → ℝ) :
    (∫ x : E d, h ((frame d).symm x)) = ∫ x : V d, h x :=
  (volume_euclidean d).2.integral_comp (frame d).symm.toHomeomorph.measurableEmbedding h

theorem admissible_euclidean (h : V d → ℝ) :
    Admissible h ↔
      (∀ᵐ x : E d, 0 ≤ h ((frame d).symm x)) ∧
      Integrable (h ∘ (frame d).symm) ∧
      Integrable (fun x : E d => ‖x‖^2 * h ((frame d).symm x)) := by
  have he : (fun x : E d => ‖x‖^2 * h ((frame d).symm x)) =
      (fun v : V d => lengthSq v * h v) ∘ (frame d).symm := by
    ext x
    simp only [Function.comp_apply, ← length_sq_euclidean, ContinuousLinearEquiv.apply_symm_apply]
  have hm := (frame d).symm.toHomeomorph.measurableEmbedding
  rw [he, (volume_euclidean d).2.integrable_comp_emb hm,
    (volume_euclidean d).2.integrable_comp_emb hm]
  refine and_congr_left' ?_
  constructor
  · exact fun hh => (volume_euclidean d).2.quasiMeasurePreserving.ae hh
  · intro hh
    simpa using (volume_euclidean d).1.quasiMeasurePreserving.ae hh

theorem tests_euclidean (φ : V d → ℝ) :
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ↔
    ContDiff ℝ ∞ (φ ∘ (frame d).symm) ∧ HasCompactSupport (φ ∘ (frame d).symm) := by
  constructor
  · rintro ⟨hp,hc⟩
    exact ⟨hp.comp (frame d).symm.contDiff, hc.comp_homeomorph (frame d).symm.toHomeomorph⟩
  · rintro ⟨hp,hc⟩
    have h₁ : ContDiff ℝ ∞ ((φ ∘ (frame d).symm) ∘ frame d) := hp.comp (frame d).contDiff
    have h₂ : HasCompactSupport ((φ ∘ (frame d).symm) ∘ frame d) :=
      hc.comp_homeomorph (frame d).toHomeomorph
    simpa [Function.comp_def] using And.intro h₁ h₂

theorem derivative_euclidean (φ : V d → ℝ) (hφ : Differentiable ℝ φ)
    (x : V d) (i : Fin d) :
    derivAt i φ x =
      fderiv ℝ (φ ∘ (frame d).symm) (frame d x) (frame d (Pi.single i 1)) := by
  rw [((hφ _).hasFDerivAt.comp (frame d x) (frame d).symm.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  simp [derivAt]

/-- Usual coordinate direction in Euclidean space. -/
def euclidDeriv (i : Fin d) (φ : E d → ℝ) (x : E d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

theorem frame_single (i : Fin d) :
    frame d (Pi.single i 1) = EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [frame]
  · simp [frame,h]

theorem hessian_euclidean (φ : V d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (x : V d) (i j : Fin d) :
    derivAt i (derivAt j φ) x =
      euclidDeriv i (euclidDeriv j (φ ∘ (frame d).symm)) (frame d x) := by
  have hd : ContDiff ℝ ∞ (derivAt j φ) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have he : (derivAt j φ) ∘ (frame d).symm = euclidDeriv j (φ ∘ (frame d).symm) := by
    ext y
    rw [Function.comp_apply, derivative_euclidean φ (hφ.differentiable (by simp)),
      ContinuousLinearEquiv.apply_symm_apply, frame_single]
    rfl
  rw [derivative_euclidean _ (hd.differentiable (by simp)), he, frame_single]
  rfl

/-- The full test kernel directly on Euclidean space. -/
def EuclideanK (φ : E d → ℝ) (v w : E d) : ℝ :=
  (∑ i, ∑ j, ((‖v-w‖^2 * (if i = j then 1 else 0) - (v i - w i)*(v j - w j))
      / ((d : ℝ) - 1)) * euclidDeriv i (euclidDeriv j φ) v) -
    2 * ∑ i, (v i - w i) * euclidDeriv i φ v

theorem kernel_euclidean (φ : V d → ℝ) (hφ : ContDiff ℝ ∞ φ) (v w : V d) :
    K φ v w = EuclideanK (φ ∘ (frame d).symm) (frame d v) (frame d w) := by
  have he (i : Fin d) : derivAt i φ v = euclidDeriv i (φ ∘ (frame d).symm) (frame d v) := by
    rw [derivative_euclidean _ (hφ.differentiable (by simp)), frame_single]
    rfl
  simp only [EuclideanK, K, a, hessian_euclidean _ hφ, he, ← map_sub, length_sq_euclidean]
  rfl

end
end Article
