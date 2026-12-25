module
public import Sharp.Observation
public import Sharp.Projection

@[expose] public section
namespace Landau.Sharp
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projection with the axial penalty and arbitrary upper bounds on the
three pre-observation moments. -/
theorem axial_bound (hm : m ≤ m₀) (S F U : Lp ℝ 2 μ)
    {X a J R c l : ℝ} (hx : 0 < X) (hl : 0 ≤ l)
    (hF : AEStronglyMeasurable[m] F μ) (hX : ‖F‖ ^ 2 = X)
    (hs : ⟪S, F⟫ = 1) (ha : ⟪U, F⟫ = a)
    (hJ : ‖S‖ ^ 2 - 1 / X ≤ J) (hR : ‖U‖ ^ 2 - a^2 / X ≤ R)
    (hc : ⟪S, U⟫ - a / X ≤ c) :
    ⟪observed hm S, U⟫ - l * ‖observed hm S‖ ^ 2 ≤
      (a-l)/X + projectionBound R J c l := by
  have ht : ‖residual F S X 1‖ ^ 2 ≤ J := by
    rw [residual_norm F S hx hX hs, one_pow]
    exact hJ
  have hu : ‖residual F U X a‖ ^ 2 ≤ R := by
    rw [residual_norm F U hx hX ha]
    exact hR
  have hcross : ⟪residual F S X 1, residual F U X a⟫ ≤ c := by
    rw [residual_inner F S U hx hX hs ha, one_mul]
    exact hc
  rw [axial_split F _ U l hx hX ((observed_pair hm S F hF).trans hs) ha]
  exact add_le_add le_rfl (projection_bound ((sq_nonneg _).trans hu) ((sq_nonneg _).trans ht)
    hl ht hu hcross (observed_residual hm S F hx hF hX hs))

/-- The sufficient test in Section 21, with upper bounds on the three axial
moments. T is an upper bound for the transverse trace term. This lemma
starts at the score pairing, before the final scalar comparison. -/
theorem trace_test (hm : m ≤ m₀) (S F U H : Lp ℝ 2 μ)
    (Sp W Z M Fp : Lp E 2 μ) {s u q dQ T X a J R c l α b : ℝ}
    (hs : 0 ≤ s) (hu : 0 < u) (hx : 0 < X) (hl : 0 ≤ l) (hα : α ≤ 1)
    (hF : AEStronglyMeasurable[m] F μ) (hX : ‖F‖ ^ 2 = X)
    (hS : ⟪S, F⟫ = 1) (ha : ⟪U, F⟫ = a)
    (hJ : ‖S‖ ^ 2 - 1 / X ≤ J) (hR : ‖U‖ ^ 2 - a^2 / X ≤ R)
    (hc : ⟪S, U⟫ - a / X ≤ c)
    (hb : α = 1 ∨ -⟪observed hm S, H⟫ ≤ b)
    (hFp : AEStronglyMeasurable[m] Fp μ) (hf : ⟪Sp, Fp⟫ = q)
    (hw : ⟪W, Sp⟫ = q) (hz : ⟪W, Z⟫ = u * dQ)
    (hr : ⟪W, M⟫ = 0) (hmean : ⟪Sp - W + Z, M⟫ = 0)
    (ht : s * dQ + s / (4 * u) * (‖Sp - W + Z‖ ^ 2 + ‖M‖ ^ 2) ≤ T) :
    ⟪observed hm Sp, (s / u) • (W + Z + M - Fp)⟫ +
      ⟪observed hm S, U - (1-α) • H⟫ - l * ‖observed hm S‖ ^ 2 ≤
      T + (a-l)/X + projectionBound R J c l + (1-α)*b := by
  have hax := axial_bound hm S F U hx hl hF hX hS ha hJ hR hc
  have hmixed : (1-α) * (-⟪observed hm S, H⟫) ≤ (1-α) * b := by
    rcases hb with rfl|h
    · simp
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hα)
  rw [conditional_trace hm Sp W Z M Fp s u q dQ hu hFp hf hw hz hr hmean,
    inner_sub_right, real_inner_smul_right]
  have hnon := mul_nonneg (show 0 ≤ s / (4 * u) by positivity)
    (sq_nonneg ‖(2:ℝ) • observed hm Sp - Sp - (W + Z + M)‖)
  linarith only [hmixed, hax, ht, hnon]

#print axioms axial_bound
#print axioms trace_test
end
end Landau.Sharp
