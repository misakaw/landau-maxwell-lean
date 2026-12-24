module

public import Landau.Gap
public import Landau.Normalization

@[expose] public section

/-! Exact gap above d and nonnegativity of the original, untruncated difference. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {d : ℕ} {ρ : Space d → ℝ} {G : VectorField d}

def gapTerm (ρ : Space d → ℝ) (G : VectorField d) (i : Fin d) :=
  (diagonal (densityMeasure ρ) i - 1)^2 / order d +
    diffusivity (densityMeasure ρ) i * defect ρ G i

def gapRotation (G : VectorField d) :=
  1/order d * half (fun i j => componentEnergy G (.inr (i,j)))

def gapSum (ρ : Space d → ℝ) (G : VectorField d) :=
  (∑ i, gapTerm ρ G i) + gapRotation G

theorem gapRotation_nonneg (hd : 2 ≤ d) (G : VectorField d) : 0 ≤ gapRotation G :=
  mul_nonneg (div_nonneg zero_le_one (order_pos hd).le)
    (half_nonnegative fun _ _ => mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))

theorem Standard.gapTerm_nonneg (h : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (G : VectorField d) (i : Fin d) : 0 ≤ gapTerm ρ G i :=
  add_nonneg (div_nonneg (sq_nonneg _) (order_pos hd).le)
    (mul_nonneg (h.diffusivity_nonneg hd i) (defect_nonneg _ _ _))

theorem Standard.gap_nonneg (h : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (G : VectorField d) : 0 ≤ gapSum ρ G :=
  add_nonneg (Finset.sum_nonneg fun i _ => h.gapTerm_nonneg hd G i) (gapRotation_nonneg hd G)

theorem Standard.defect_le_gap (h : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (G : VectorField d) (i : Fin d) :
    diffusivity (densityMeasure ρ) i * defect ρ G i ≤ gapSum ρ G := by
  calc
    _ ≤ gapTerm ρ G i := le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (order_pos hd).le)
    _ ≤ ∑ j, gapTerm ρ G j :=
      Finset.single_le_sum (fun j _ => h.gapTerm_nonneg hd G j) (Finset.mem_univ i)
    _ ≤ _ := le_add_of_nonneg_right (gapRotation_nonneg hd G)

theorem Density.closedF_gap (h : Density ρ) (hs : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ c, MemLp (fieldComponent G c) 2 volume) :
    closedF ρ = ENNReal.ofReal (d + gapSum ρ G) := by
  have hh (i : Fin d) : MemLp (fun x => G x i) 2 volume := hm (.inl i)
  have hi : (∑ i, (1 - (d:ℝ) / order d * (diagonal (densityMeasure ρ) i - 1))) = d := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs.trace_shift,mul_zero,sub_zero,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [hs.weighted_sum hd hg hm,sum_weights]
  simp_rw [fun i => h.weighted_residual hs hd hg hh i]
  rw [Finset.sum_add_distrib,hi,add_assoc]
  rfl

theorem Density.closedD_gap (h : Density ρ) (hs : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (hg : WeakGradient (sqrtDensity ρ) G) (hm : ∀ c, MemLp (fieldComponent G c) 2 volume) :
    closedD ρ = ENNReal.ofReal (gapSum ρ G) := by
  rw [closedD_of_standard hs,h.closedF_gap hs hd hg hm,
    ← ENNReal.ofReal_sub _ (Nat.cast_nonneg d),add_sub_cancel_left]

theorem Density.normal_lower (h : Density ρ) (hs : Standard (densityMeasure ρ)) (hd : 2 ≤ d) :
    ENNReal.ofReal d ≤ closedF ρ := by
  by_cases hi : closedF ρ = ⊤
  · rw [hi]; exact le_top
  obtain ⟨G,hg,hc⟩ := exists_finite_gradient hi
  have hm := hs.component_mem hd (density_ac ρ) hg hc
  rw [h.closedF_gap hs hd hg hm]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hs.gap_nonneg hd G))

theorem Density.F_ge_mass (h : Density ρ) (hd : 2 ≤ d) (h₂ : SecondMoments (densityMeasure ρ)) :
    ENNReal.ofReal (d * (mass (densityMeasure ρ))^2) ≤ closedF ρ := by
  let m := mass (densityMeasure ρ)
  have h₀ : 0 ≤ m := ENNReal.toReal_nonneg
  rcases h₀.eq_or_lt with hz|hm
  · change ENNReal.ofReal (d * m^2) ≤ _
    rw [← hz]; simp
  obtain ⟨P,hp⟩ := h.normalization hd h₂ hm
  have hk := inv_pos.mpr hm
  have hs : Standard (densityMeasure (P.density m⁻¹ ρ)) := by
    rw [P.density_image hk]; exact hp
  have he := (P.density_valid hk h).normal_lower hs hd
  rw [P.closedF_image hk h] at he
  apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hk).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp
  rw [← ENNReal.ofReal_pow hk.le,← ENNReal.ofReal_mul (sq_nonneg _)]
  change ENNReal.ofReal (m⁻¹^2 * (d * m^2)) ≤ _
  rw [show m⁻¹^2 * (d * m^2) = (d:ℝ) by field_simp,ENNReal.ofReal_pow hk.le]
  exact he

theorem Density.F_eq_D_add (h : Density ρ) (hd : 2 ≤ d) (h₂ : SecondMoments (densityMeasure ρ)) :
    closedF ρ = closedD ρ + ENNReal.ofReal (d * (mass (densityMeasure ρ))^2) :=
  (tsub_add_cancel_of_le (h.F_ge_mass hd h₂)).symm

theorem Density.zero_residual (h : Density ρ) (hs : Standard (densityMeasure ρ)) (hd : 2 ≤ d)
    (hz : closedD ρ = 0) : ∃ G, WeakGradient (sqrtDensity ρ) G ∧
      (∀ c, MemLp (fieldComponent G c) 2 volume) ∧
      ∀ i, ∀ᵐ x, 2 * G x i + sqrtDensity ρ x * x i = 0 := by
  have hi : closedF ρ ≠ ⊤ := by
    rw [h.F_eq_D_add hd hs.toSecondMoments,hz,zero_add]
    exact ENNReal.ofReal_ne_top
  obtain ⟨G,hg,hc⟩ := exists_finite_gradient hi
  have hm := hs.component_mem hd (density_ac ρ) hg hc
  rw [h.closedD_gap hs hd hg hm,ENNReal.ofReal_eq_zero] at hz
  refine ⟨G,hg,hm,fun i => ?_⟩
  have hp := hs.diffusivity_pos i hd (density_ac ρ)
  have hn := (hs.defect_le_gap hd G i).trans hz
  have he : defect ρ G i = 0 := by
    apply le_antisymm _ (defect_nonneg _ _ _)
    exact nonpos_of_mul_nonpos_right hn hp
  have hm' (j : Fin d) : MemLp (fun x => G x j) 2 volume := hm (.inl j)
  have hi' := (h.residual_mean hs hg hm' i).integrable
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi').mp he
  exact ha.mono fun _ hx => sq_eq_zero_iff.mp hx

end
end Landau.Velocity
