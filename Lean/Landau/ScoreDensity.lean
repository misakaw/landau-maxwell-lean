module

public import Landau.ScoreDiagonal
public import Landau.SquareGap

@[expose] public section

/-! The logarithmic derivative on the set of positive density, extended
by zero on the vacuum. Integration by parts only uses the square root. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}


def weakScore (ρ : Space d → ℝ) (G : VectorField d) (x : Space d) :=
  (2/sqrtDensity ρ x) • G x

variable {ρ : Space d → ℝ} {G : VectorField d}

theorem score_field (ρ : Space d → ℝ) (G : VectorField d) (c : Channel d) (x : Space d) :
    fieldComponent (weakScore ρ G) c x = 2/sqrtDensity ρ x * fieldComponent G c x := by
  rcases c with i|⟨i,j⟩
  · rfl
  · simp only [fieldComponent,channelField,weakScore,skewField,Pi.smul_apply,smul_eq_mul]
    ring

namespace Density

theorem score_weighted (h : Density ρ) (i : Fin d) (x : Space d) :
    ρ x * weakScore ρ G x i = 2 * sqrtDensity ρ x * G x i := by
  have he : sqrtDensity ρ x ^ 2 = ρ x := Real.sq_sqrt (h.nonneg x)
  change ρ x * (2/sqrtDensity ρ x * G x i) = _
  rw [← he]
  by_cases hx : sqrtDensity ρ x = 0
  · simp [hx]
  field_simp

theorem score_energy (h : Density ρ) (hm : ∀ c, MemLp (fieldComponent G c) 2 volume)
    (hz : ∀ᵐ x, sqrtDensity ρ x = 0 → G x = 0) (c : Channel d) :
    Mean (densityMeasure ρ) (componentEnergy G c) (fun x => fieldComponent (weakScore ρ G) c x ^ 2) := by
  have he : (fun x => ρ x * fieldComponent (weakScore ρ G) c x ^ 2) =ᵐ[volume]
      (fun x => 4 * fieldComponent G c x ^ 2) := by
    filter_upwards [hz] with x hx
    have hρ : sqrtDensity ρ x ^ 2 = ρ x := Real.sq_sqrt (h.nonneg x)
    rw [score_field,← hρ]
    by_cases hv : sqrtDensity ρ x = 0
    · rcases c with i|⟨i,j⟩ <;> simp [hv,fieldComponent,hx hv,channelField,skewField]
    field_simp
    ring
  refine ⟨h.integrable_iff.mpr (((hm c).integrable_sq.const_mul 4).congr he.symm),?_⟩
  rw [h.integral_formula,integral_congr_ae he,integral_const_mul]
  rfl

theorem score_mem (h : Density ρ) (hm : ∀ c, MemLp (fieldComponent G c) 2 volume)
    (hz : ∀ᵐ x, sqrtDensity ρ x = 0 → G x = 0) (c : Channel d) :
    MemLp (fieldComponent (weakScore ρ G) c) 2 (densityMeasure ρ) := by
  have hs : AEStronglyMeasurable (fieldComponent (weakScore ρ G) c) (densityMeasure ρ) := by
    apply AEStronglyMeasurable.mono_ac (density_ac ρ)
    have he := funext (score_field ρ G c)
    rw [he]
    exact ((aemeasurable_const.div h.sqrt_mem.aemeasurable).mul
      (hm c).aemeasurable).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hs).mpr (h.score_energy hm hz c).integrable

theorem score_zero (h : Density ρ) (hg : WeakGradient (sqrtDensity ρ) G)
    (hm : ∀ i, MemLp (fun x => G x i) 2 volume) (i : Fin d) :
    Mean (densityMeasure ρ) 0 (fun x => weakScore ρ G x i) := by
  have hi : Integrable (fun x => 2 * sqrtDensity ρ x * G x i) := by
    simp_rw [mul_assoc]
    exact (h.sqrt_mem.integrable_mul (hm i)).const_mul _
  have hj : Integrable (fun x => ρ x * D i (fun _ => 1) x) := by
    simp [D_const]
  have he := h.global_parts hg hm (.inl i) (fun _ => 1) contDiff_const
    (by simpa only [mul_one] using h.integrable) hj (by simpa only [mul_one,fieldComponent,channelField] using hi)
  change (∫ x, 2 * sqrtDensity ρ x * G x i * 1) =
    -(∫ x, ρ x * D i (fun _ => 1) x) at he
  constructor
  · rw [h.integrable_iff]
    simp_rw [h.score_weighted]
    exact hi
  rw [h.integral_formula]
  simp_rw [h.score_weighted]
  simpa only [mul_one,D_const,mul_zero,integral_zero,neg_zero] using he

theorem score_one (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ i, MemLp (fun x => G x i) 2 volume)
    (i j : Fin d) : Mean (densityMeasure ρ) (if i = j then -1 else 0)
      (fun x => weakScore ρ G x i * x j) := by
  let _ := hs.prob
  have h₀ := h.integrable_iff.mp (hs.mean_coord j).integrable
  have h₁ : Integrable (fun x => ρ x * D i (fun y => y j) x) := by
    simp_rw [D_coord]
    exact h.integrable.mul_const _
  have h₂ : Integrable (fun x => 2 * sqrtDensity ρ x * G x i * x j) := by
    refine (((h.velocity_mem hs.toSecondMoments j).integrable_mul (hm i)).const_mul 2).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply,velocityRoot]
    ring
  have he := h.global_parts hg hm (.inl i) (fun y => y j) (contDiff_apply ℝ _ j) h₀ h₁ h₂
  change (∫ x, 2 * sqrtDensity ρ x * G x i * x j) =
    -(∫ x, ρ x * D i (fun y => y j) x) at he
  constructor
  · rw [h.integrable_iff]
    simp_rw [← mul_assoc,h.score_weighted]
    exact h₂
  rw [h.integral_formula]
  simp_rw [← mul_assoc,h.score_weighted]
  rw [he]
  by_cases hij : i = j <;> simp [D_coord,hij,← h.mass_eq,hs.mass_one]

theorem score_standard (h : Density ρ) (hs : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ c, MemLp (fieldComponent G c) 2 volume)
    (hz : ∀ᵐ x, sqrtDensity ρ x = 0 → G x = 0) :
    collisionProduction (densityMeasure ρ) (weakScore ρ G) = closedD ρ := by
  have hi (i : Fin d) : MemLp (fun x => G x i) 2 volume := hm (.inl i)
  have hc : ScoreIdentities (densityMeasure ρ) (weakScore ρ G) :=
    ⟨h.score_mem hm hz,h.score_zero hg hi,h.score_one hs hg hi⟩
  rw [hc.collision_eq hs hd (h.score_energy hm hz),closedD_of_standard hs,hs.weighted_sum hd hg hm,
    ENNReal.ofReal_sub _ (Nat.cast_nonneg d)]

end Density


end
end Landau.Velocity
