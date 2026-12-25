module
public import Sharp.RootScores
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

/-- Among all random scores on an arbitrary realization of the output,
the minimum weighted quadratic cost equals the closed Fisher information. -/
theorem score_minimum (hd : 2 ≤ d) (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) :
    IsLeast {z : ℝ | ∃ U : Channel d → Ω → ℝ, WeakScores P Y U ∧
          scoreCost P (prescribed (ν 0) t) 1 U = z}
      (dissipationAt ν t + (d:ℝ)) := by
  have low : ∀ U : Channel d → Ω → ℝ, WeakScores P Y U →
      dissipationAt ν t + (d:ℝ) ≤ scoreCost P (prescribed (ν 0) t) 1 U :=
    fun _ h => score_bound hd hv ht hy h
  refine ⟨?_,?_⟩
  case refine_2 =>
    rintro _ ⟨U,hu,rfl⟩
    exact low U hu
  let ρ := canonicalDensity (ν t)
  obtain ⟨hf,he,_,hn⟩ := hv.regular (static_estimate hd) ht
  have hs : Standard (densityMeasure ρ) := he ▸ hv.normal t ht.le
  have := hs.prob
  have hy' : MeasurePreserving Y P (densityMeasure ρ) := he ▸ hy
  have hsum : closedF ρ = closedD ρ + ENNReal.ofReal (d:ℝ) := by
    rw [hf.F_eq_D_add hd hs.toSecondMoments,hs.mass_one,one_pow,mul_one]
  have hf' : closedF ρ ≠ ⊤ := by
    rw [hsum]
    exact ENNReal.add_ne_top.mpr ⟨hn,ENNReal.ofReal_ne_top⟩
  obtain ⟨G,hG,hcost⟩ := exists_finite_gradient hf'
  have hm := hs.component_mem hd (density_ac ρ) hG hcost
  let U := rootScore ρ G
  have hu : WeakScores (densityMeasure ρ) id U := rootScore_weak hf hs hG hm
  have hu' (c) : Mean P (∫ x, U c x ^ 2 ∂densityMeasure ρ) (fun ω => U c (Y ω)^2) :=
    (show Mean (densityMeasure ρ) (∫ x, U c x ^ 2 ∂densityMeasure ρ) (fun x => U c x ^ 2)
      from ⟨(hu c).1.integrable_sq,rfl⟩).preserving hy'
  have hk : WeakScores P Y (fun c ω => U c (Y ω)) := by
    intro c
    refine ⟨(memLp_two_iff_integrable_sq
      ((hu c).1.aestronglyMeasurable.comp_measurePreserving hy')).mpr (hu' c).integrable, ?_⟩
    intro n x
    have hp := (rescaling_reg n).2.1
    let k := kernel (regR n) (regS n) x
    have h0 : Integrable (fun y => k y * U c y) (densityMeasure ρ) := by
      apply ((hu c).1.integrable (by norm_num)).bdd_mul
        (smooth_kernel_right _ _ _).continuous.aestronglyMeasurable
        (c := (Real.sqrt (Real.pi*(2*regS n)))⁻¹ ^ d)
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs,abs_of_pos (kernel_pos _ _ _ hp)]
      exact gauss_bound _ hp
    have h1 := channel_kernel (densityMeasure ρ) c x (regR n) hp
    have h2 : Mean (densityMeasure ρ) (∫ y, X c k y ∂densityMeasure ρ)
        (fun y => k y * U c y) := ⟨h0,(hu c).2 n x⟩
    exact (h2.preserving hy').value.trans (h1.value.trans (h1.preserving hy').value.symm)
  refine ⟨_,hk,le_antisymm ?_ (low _ hk)⟩
  have hw := hs.weights_pos hd (density_ac ρ)
  have pos : 0 ≤ ∑ c, weights (diffusivity (densityMeasure ρ)) (order d) c *
      componentEnergy G c := by
    exact Finset.sum_nonneg fun c _ => mul_nonneg (hw c).le
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
  have hh := congrArg ENNReal.toReal (hs.weighted_sum hd hG hm)
  rw [hsum,ENNReal.toReal_add hn ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Nat.cast_nonneg _),ENNReal.toReal_ofReal pos] at hh
  rw [dissipationAt,hh,← hv.prescribed_eq ht.le]
  have hc : diffusivity (ν t) = diffusivity (densityMeasure ρ) := congrArg diffusivity he
  rw [scoreCost,hc]
  refine Finset.sum_le_sum fun c _ => ?_
  have hsc : scaling 1 c = 1 := by cases c <;> rfl
  rw [hsc,one_pow,div_one,(hu' c).value]
  exact mul_le_mul_of_nonneg_left (rootScore_cost hf c (hm c)).2 (hw c).le

#print axioms score_minimum
end
end Landau.Sharp
