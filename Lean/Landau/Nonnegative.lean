module

public import Landau.VelocitySlice

@[expose] public section

/-! Nonnegativity of entropy production in the normalized setting. -/

namespace Landau.Velocity
open MeasureTheory Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {d : ℕ} {u : Space d → ℝ}

theorem rotation_nonneg : 0 ≤ Rotation.vMean u :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => energy_nonneg _ _)
    (by norm_num)

theorem reciprocal_trace (T : Fin d → ℝ) (hp : ∀ i, 0 < T i)
    (ht : ∑ i, T i = (d:ℝ)) : (d:ℝ) ≤ ∑ i, 1/T i := by
  have h (i : Fin d) : 2 - T i ≤ 1/T i := by
    rw [le_div_iff₀ (hp i)]
    linarith only [sq_nonneg (T i - 1)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib,ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith only [hs]

theorem Regular.production_nonneg [IsProbabilityMeasure (law u)] (h : Regular u)
    (hd : 2 ≤ d) (ht : ∑ i, temp u i = (d:ℝ)) :
    0 ≤ production u (diffusion u) ((d:ℝ)-1) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (d:ℝ)-1 := by linarith
  have h₀ (i : Fin d) :
      ((d:ℝ)*(1/temp u i)-1)*((d:ℝ)-1)⁻¹ ≤ diffusion u i * info u i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.info_lower i) (h.diffusion_pos hd ht i).le)
    have := h.temp_pos i
    unfold diffusion
    field_simp
    exact le_rfl
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₀ i
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have h₁ := mul_le_mul_of_nonneg_left (reciprocal_trace (temp u) h.temp_pos ht)
    (by positivity : (0:ℝ) ≤ d)
  have h₂ : (d:ℝ) ≤ ((d:ℝ)*(∑ i, 1/temp u i) - d)*((d:ℝ)-1)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hq]
    linarith only [h₁]
  unfold production fisher
  exact sub_nonneg.mpr (le_add_of_nonneg_of_le (div_nonneg rotation_nonneg hq.le) (h₂.trans hs))

end
end Landau.Velocity
