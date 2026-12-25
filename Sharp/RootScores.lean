module
public import Sharp.ScoreBound
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → Space d} {S : Ω → ℝ} {r s : ℝ}

variable {ρ : Space d → ℝ} {G : VectorField d}

def rootScore (ρ : Space d → ℝ) (G : VectorField d) (c : Channel d) (x : Space d) : ℝ :=
  -2 * fieldComponent G c x / sqrtDensity ρ x

theorem rootScore_cost (h : Density ρ) (c : Channel d) (hm : MemLp (fieldComponent G c) 2 volume) :
    MemLp (rootScore ρ G c) 2 (densityMeasure ρ) ∧
      (∫ x, rootScore ρ G c x ^ 2 ∂densityMeasure ρ) ≤ componentEnergy G c := by
  have ha : AEStronglyMeasurable (rootScore ρ G c) volume :=
    ((aemeasurable_const.mul hm.aestronglyMeasurable.aemeasurable).div
      h.sqrt_mem.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have he (x) : ρ x * rootScore ρ G c x ^ 2 ≤ 4 * fieldComponent G c x ^ 2 := by
    have hs : sqrtDensity ρ x ^ 2 = ρ x := Real.sq_sqrt (h.nonneg x)
    by_cases hz : sqrtDensity ρ x = 0
    · rw [← hs,hz,zero_pow (by decide : 2 ≠ 0),zero_mul]
      positivity
    rw [← hs,rootScore,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 hz)]
    norm_num [mul_pow]
  have hi : Integrable (fun x => ρ x * rootScore ρ G c x ^ 2) :=
    (hm.integrable_sq.const_mul 4).mono'
      (h.integrable.aestronglyMeasurable.mul (ha.pow 2)) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h.nonneg x) (sq_nonneg _))]
        exact he x)
  refine ⟨(memLp_two_iff_integrable_sq (ha.mono_ac (density_ac ρ))).mpr
    (h.integrable_iff.mpr hi), ?_⟩
  rw [h.integral_formula,componentEnergy,← integral_const_mul]
  exact integral_mono hi (hm.integrable_sq.const_mul _) he

theorem rootScore_weak (h : Density ρ) (hs : Standard (densityMeasure ρ))
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ c, MemLp (fieldComponent G c) 2 volume) :
    WeakScores (densityMeasure ρ) id (rootScore ρ G) := by
  have := hs.prob
  intro c
  refine ⟨(rootScore_cost h c (hm c)).1,?_⟩
  intro n x
  let r := regR n
  let s := regS n
  have hr : 0 < r := (rescaling_reg n).1
  have hp : 0 < s := (rescaling_reg n).2.1
  have h1 : (∫ y, kernel r s x y * (sqrtDensity ρ y * fieldComponent G c y)) =
      (scaling r c/2) * X c (mix (densityMeasure ρ) r s) x := by
    rcases c with i|⟨i,j⟩
    · exact Dynamics.weak_kernel_coordinate_identity h hs G hg (fun k => hm (.inl k)) i x hr hp
    exact Dynamics.weak_kernel_rotation_identity h hs G hg hm i j x hp
  have h2 := X_exp c (smooth_logMix (densityMeasure ρ) r hp) x
  simp_rw [exp_logMix _ r hp] at h2
  change (∫ y, kernel r s x y * rootScore ρ G c y ∂densityMeasure ρ) =
    ∫ y, X c (kernel r s x) y ∂densityMeasure ρ
  rw [(channel_kernel (densityMeasure ρ) c x r hp).value,← h2,h.integral_formula]
  calc
    _ = -2 * ∫ y, kernel r s x y * (sqrtDensity ρ y * fieldComponent G c y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have he : sqrtDensity ρ y ^ 2 = ρ y := Real.sq_sqrt (h.nonneg y)
      by_cases hz : sqrtDensity ρ y = 0
      · simp [← he,hz]
      dsimp only [rootScore]
      rw [← he]
      field_simp
    _ = _ := by rw [h1]; ring

#print axioms rootScore_cost
#print axioms rootScore_weak
end
end Landau.Sharp
