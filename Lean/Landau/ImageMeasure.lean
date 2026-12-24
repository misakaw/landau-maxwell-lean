module

public import Landau.SimilarityKernel

@[expose] public section

/-! Integrating against the image under a velocity similarity and a mass change. -/

namespace Landau.Velocity.Similarity
open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} (P : Similarity d) {k : ℝ} {μ : Measure (Space d)} {φ : Space d → ℝ}

def image (k : ℝ) (μ : Measure (Space d)) := ENNReal.ofReal k • μ.map P.act

theorem image_univ (k : ℝ) (μ : Measure (Space d)) :
    P.image k μ univ = ENNReal.ofReal k * μ univ := by
  simp [image,Measure.map_apply P.measurable]

theorem image_mass (hk : 0 < k) (μ : Measure (Space d)) :
    mass (P.image k μ) = k * mass μ := by
  rw [mass,Measure.real,P.image_univ,ENNReal.toReal_mul,ENNReal.toReal_ofReal hk.le]
  rfl

theorem image_finite (k : ℝ) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (P.image k μ) :=
  ⟨by rw [P.image_univ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem image_integral (hk : 0 < k) (μ : Measure (Space d)) (f : Space d → ℝ) :
    (∫ y, f y ∂P.image k μ) = k * ∫ x, f (P.act x) ∂μ := by
  rw [image,integral_smul_measure,ENNReal.toReal_ofReal hk.le,smul_eq_mul,
    P.embedding.integral_map]

theorem image_lintegral (k : ℝ) (μ : Measure (Space d)) (f : Space d → ℝ≥0∞) :
    (∫⁻ y, f y ∂P.image k μ) = ENNReal.ofReal k * ∫⁻ x, f (P.act x) ∂μ := by
  rw [image,lintegral_smul_measure,P.embedding.lintegral_map,smul_eq_mul]

theorem image_prod (k : ℝ) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    (P.image k μ).prod (P.image k μ) =
      ENNReal.ofReal k • ENNReal.ofReal k • (μ.prod μ).map (Prod.map P.act P.act) := by
  rw [image,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.map_prod_map μ μ P.measurable P.measurable]

theorem image_pairing (hk : 0 < k) (μ : Measure (Space d)) (φ : Space d → ℝ) :
    pairing (P.image k μ) φ = k * pairing μ (φ ∘ P.act) := P.image_integral hk μ φ

theorem image_collision (hk : 0 < k) (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hφ : ContDiff ℝ ∞ φ) :
    collision (P.image k μ) φ = k^2 * collision μ (φ ∘ P.act) := by
  rw [collision,P.image_prod,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal hk.le,smul_eq_mul,smul_eq_mul,
    (P.embedding.prodMap P.embedding).integral_map,← mul_assoc,← sq]
  unfold collision
  simp_rw [fun x y => P.kernel_eq x y hφ]
  rfl

theorem image_absolute (k : ℝ) [IsFiniteMeasure μ] (hφ : ContDiff ℝ ∞ φ)
    (ha : Integrable (fun p => collisionKernel (φ ∘ P.act) p.1 p.2) (μ.prod μ)) :
    Integrable (fun p => collisionKernel φ p.1 p.2) ((P.image k μ).prod (P.image k μ)) := by
  rw [P.image_prod]
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [(P.embedding.prodMap P.embedding).integrable_map_iff]
  simp_rw [fun x y => P.kernel_eq x y hφ] at ha
  exact ha

theorem act_mem [IsFiniteMeasure μ] (h : SecondMoments μ) (i : Fin d) :
    MemLp (fun x => P.act x i) 2 μ := by
  have he : (fun x => P.act x i) =
      fun x => (∑ j, P.entry i j * x j) + P.offset i := by
    funext x
    rw [P.coord]; rfl
  rw [he]
  exact (memLp_finsetSum Finset.univ (f := fun j (x : Space d) => P.entry i j * x j)
    (fun j _ => (h.velocity j).const_mul _)).add (memLp_const _)

theorem image_second (k : ℝ) [IsFiniteMeasure μ] (h : SecondMoments μ) :
    SecondMoments (P.image k μ) := by
  constructor
  intro i
  apply MemLp.smul_measure _ ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable
    P.measurable.aemeasurable).mpr (P.act_mem h i)

theorem image_moment_bound (hk : 0 < k) [IsFiniteMeasure μ] (h : SecondMoments μ) :
    (∫ y, r2 y ∂P.image k μ) ≤ k * (2 * (P.factor * (∫ x, r2 x ∂μ) + r2 P.offset * mass μ)) := by
  rw [P.image_integral hk μ r2]
  apply mul_le_mul_of_nonneg_left _ hk.le
  have hi : Integrable (fun x => r2 (P.act x)) μ := by
    unfold r2
    exact integrable_finsetSum _ fun i _ => (P.act_mem h i).integrable_sq
  have hj := h.total.integrable.const_mul P.factor
  have hl := integral_mono hi ((hj.add (integrable_const (r2 P.offset))).const_mul 2) P.act_bound
  simp only [Pi.add_apply] at hl
  rw [integral_const_mul,integral_add hj (integrable_const _),integral_const_mul,integral_const,
    smul_eq_mul,mul_comm (μ.real univ)] at hl
  exact hl

end
end Landau.Velocity.Similarity
