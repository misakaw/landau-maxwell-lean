module
public import Sharp.Reduction
public import Sharp.CompactHull
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

variable {d : ℕ}

def atomicMeasure {ι : Type*} [Fintype ι] (z : ι → Space d) (w : ι → ℝ) :
    Measure (Space d) :=
  Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac (z i))

lemma atomicMeasure_prob {ι : Type*} [Fintype ι] (z : ι → Space d) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    IsProbabilityMeasure (atomicMeasure z w) := by
  refine ⟨?_⟩
  rw [atomicMeasure, Measure.sum_apply _ MeasurableSet.univ]
  rw [tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (by intro i hi; exact hw i)]
  rw [hsum]
  norm_num

lemma integral_atomicMeasure {ι : Type*} [Fintype ι]
    (z : ι → Space d) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (g : Space d → ℝ) :
    (∫ x, g x ∂atomicMeasure z w) = ∑ i, w i * g (z i) := by
  rw [atomicMeasure]
  rw [integral_sum_dirac (f := g) (x := z) (c := fun i => ENNReal.ofReal (w i))
    (fun i => ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal (hw _), smul_eq_mul, tsum_fintype]

lemma atomicMeasure_memLp_two {ι : Type*} [Fintype ι]
    (z : ι → Space d) (w : ι → ℝ) (_hw : ∀ i, 0 ≤ w i) (i : Fin d) :
    MemLp (fun x : Space d => x i) 2 (atomicMeasure z w) := by
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable]
  apply integrable_sum_dirac
  · intro j
    exact ENNReal.ofReal_ne_top
  · exact summable_of_ne_finset_zero (s := Finset.univ) (by simp)

private abbrev QuadratureIndex (d : ℕ) := (Fin d ⊕ (Fin d × Fin d)) ⊕ Unit

private def quadratureFeature {d : ℕ} (f : Space d → ℝ) (x : Space d) :
    QuadratureIndex d → ℝ
  | .inl (.inl i) => x i
  | .inl (.inr ij) => x ij.1 * x ij.2
  | .inr _ => f x

private lemma continuous_quadratureFeature {d : ℕ} {f : Space d → ℝ}
    (hf : Continuous f) : Continuous (quadratureFeature f) := by
  rw [continuous_pi_iff]
  intro j
  cases j with
  | inl q =>
      cases q with
      | inl i => exact continuous_apply i
      | inr ij => exact (continuous_apply ij.1).mul (continuous_apply ij.2)
  | inr u => exact hf

private lemma integral_apply_pi_local {ι : Type*} [Fintype ι] {μ : Measure (Space d)}
    {g : Space d → ι → ℝ} (hg : Integrable g μ) (i : ι) :
    (∫ x, g x ∂μ) i = ∫ x, g x i ∂μ := by
  simpa using ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hg).symm

private lemma quadratureFeature_integrable {d : ℕ} {μ : Measure (Space d)}
    (hμ : Standard μ) (hb : BoundedStart μ) {f : Space d → ℝ} (hf : Continuous f) :
    Integrable (quadratureFeature f) μ := by
  haveI : IsProbabilityMeasure μ := hμ.prob
  obtain ⟨k, hk⟩ := hb
  have hball : IsCompact (Metric.closedBall (0 : Space d) (k : ℝ)) := isCompact_closedBall _ _
  have hnormBound : BddAbove ((fun x => ‖f x‖) '' Metric.closedBall (0 : Space d) (k : ℝ)) :=
    hball.bddAbove_image (continuous_norm.comp_continuousOn hf.continuousOn)
  obtain ⟨C, hC⟩ := hnormBound
  have hfint : Integrable f μ := by
    apply (integrable_const C).mono' hf.aestronglyMeasurable
    filter_upwards [hk] with x hx
    have hmem : ‖f x‖ ∈ (fun y => ‖f y‖) '' Metric.closedBall (0 : Space d) (k : ℝ) :=
      ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩
    exact hC hmem
  apply integrable_pi_iff.mpr
  intro j
  cases j with
  | inl q =>
      cases q with
      | inl i => exact (hμ.velocity i).integrable (by norm_num)
      | inr ij => exact (hμ.toSecondMoments.mean_raw ij.1 ij.2).integrable
  | inr u => exact hfint

theorem exact_quadrature {d : ℕ} {μ : Measure (Space d)} (hs : Standard μ)
    (hBound : BoundedStart μ) {f : Space d → ℝ} (hf : Continuous f) :
    ∃ ρ : Measure (Space d), Standard ρ ∧
      (∃ S : Finset (Space d), S.card ≤ d * d + d + 2 ∧ ∀ᵐ x ∂ρ, x ∈ S) ∧
      (∀ i, diagonal ρ i = diagonal μ i) ∧
      (∫ x, f x ∂ρ) = ∫ x, f x ∂μ := by
  classical
  let F := quadratureFeature f
  have hIntF : Integrable F μ := quadratureFeature_integrable hs hBound hf
  obtain ⟨k, hk⟩ := hBound
  let ball : Set (Space d) := Metric.closedBall 0 (k : ℝ)
  have hball : IsCompact ball := isCompact_closedBall _ _
  have hFcont : Continuous F := continuous_quadratureFeature hf
  let K : Set (QuadratureIndex d → ℝ) := F '' ball
  have hK : IsCompact K := hball.image hFcont
  have hFmem : ∀ᵐ x ∂μ, F x ∈ convexHull ℝ K := by
    filter_upwards [hk] with x hx
    exact subset_convexHull ℝ K ⟨x, by simpa [ball, Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩
  letI : IsProbabilityMeasure μ := hs.prob
  have hbar : (∫ x, F x ∂μ) ∈ convexHull ℝ K := by
    apply (convex_convexHull ℝ K).integral_mem (compact_hull hK).isClosed hFmem hIntF
  obtain ⟨ι, instι, z, w, hzK, hAI, hwpos, hwsum, hbar⟩ :=
    eq_pos_convex_span_of_mem_convexHull hbar
  let point : ι → Space d := fun i =>
    Classical.choose ((Set.mem_image F ball (z i)).mp (hzK (Set.mem_range_self i)))
  have hpoint : ∀ i, point i ∈ ball ∧ F (point i) = z i := by
    intro i
    exact Classical.choose_spec ((Set.mem_image F ball (z i)).mp (hzK (Set.mem_range_self i)))
  have hcard : Fintype.card ι ≤ d * d + d + 2 := by
    calc
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := hAI.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (QuadratureIndex d → ℝ) + 1 := by
        exact Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = d * d + d + 2 := by
        simp [QuadratureIndex, Fintype.card_sum, Fintype.card_prod]
        omega
  let ρ := atomicMeasure point w
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hwpos i).le
  have hρprob : IsProbabilityMeasure ρ := atomicMeasure_prob point w hw0 hwsum
  have hbarCoord (j : QuadratureIndex d) :
      ∑ i, w i * F (point i) j = ∫ x, F x j ∂μ := by
    calc
      ∑ i, w i * F (point i) j = (∑ i, w i • z i) j := by
        simp [smul_eq_mul, hpoint]
      _ = (∫ x, F x ∂μ) j := congrArg (fun v : QuadratureIndex d → ℝ => v j) hbar
      _ = ∫ x, F x j ∂μ := integral_apply_pi_local hIntF j
  have hfirst (j : Fin d) : firstMoment ρ j = firstMoment μ j := by
    change (∫ x, x j ∂ρ) = ∫ x, x j ∂μ
    rw [show ρ = atomicMeasure point w from rfl, integral_atomicMeasure point w hw0]
    simpa [F, quadratureFeature] using hbarCoord (.inl (.inl j))
  have hraw (i j : Fin d) : rawMoment ρ i j = rawMoment μ i j := by
    change (∫ x, x i * x j ∂ρ) = ∫ x, x i * x j ∂μ
    rw [show ρ = atomicMeasure point w from rfl, integral_atomicMeasure point w hw0]
    simpa [F, quadratureFeature] using hbarCoord (.inl (.inr (i, j)))
  have hfun : (∫ x, f x ∂ρ) = ∫ x, f x ∂μ := by
    rw [show ρ = atomicMeasure point w from rfl, integral_atomicMeasure point w hw0]
    simpa [F, quadratureFeature] using hbarCoord (.inr ())
  have hρstandard : Standard ρ := by
    refine ⟨?_, hρprob, ?_, ?_, ?_⟩
    · refine ⟨?_⟩
      intro i
      exact atomicMeasure_memLp_two point w hw0 i
    · intro i
      rw [hfirst i, hs.centered i]
    · intro i j hij
      rw [hraw i j, hs.diagonalized i j hij]
    · calc
        ∑ i, diagonal ρ i = ∑ i, diagonal μ i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hraw i i
        _ = (d : ℝ) := hs.trace
  let S : Finset (Space d) := Finset.univ.image point
  have hS : S.card ≤ d * d + d + 2 := (Finset.card_image_le).trans hcard
  have hae : ∀ᵐ x ∂ρ, x ∈ S := by
    rw [show ρ = atomicMeasure point w from rfl, atomicMeasure, ae_iff]
    have hSc : MeasurableSet (S : Set (Space d)) := S.finite_toSet.measurableSet
    have hcom : MeasurableSet ((S : Set (Space d))ᶜ) := hSc.compl
    change (Measure.sum (fun i => ENNReal.ofReal (w i) • Measure.dirac (point i)))
      ((S : Set (Space d))ᶜ) = 0
    rw [Measure.sum_apply _ hcom]
    rw [tsum_fintype]
    apply Finset.sum_eq_zero
    intro i hi
    have hip : point i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp [smul_apply, Measure.dirac_apply, hip]
  exact ⟨ρ, hρstandard, ⟨S, hS, hae⟩, (fun i => hraw i i), hfun⟩

end
end Landau.Sharp



