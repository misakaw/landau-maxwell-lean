module
public import Sharp.ScoreBound
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
open MeasureTheory
open Landau.Velocity Landau.Velocity.Walk
open scoped ENNReal
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {d : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω]
  {P : @Measure Ω m₀} [IsProbabilityMeasure P] {Y : Ω → Space d}
  {U : Channel d → Ω → ℝ}

/-- Conditioning every channel score on a sub-σ-algebra that observes `Y`
preserves the Gaussian weak-score identities. The projection is the actual
real-valued conditional expectation `P[U c | m]`. -/
theorem conditionalScore_weakScores
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (hY : Measurable[m] Y) (hU : @WeakScores d Ω m₀ P Y U) :
    @WeakScores d Ω m₀ P Y (fun c ω => P[U c | m] ω) := by
  intro c
  refine ⟨(hU c).1.condExp (by norm_num), ?_⟩
  intro n x
  let k : Ω → ℝ := fun ω => kernel (regR n) (regS n) x (Y ω)
  have hk : Measurable[m] k := by
    dsimp [k]
    exact (smooth_kernel_right x (regR n) (regS n)).continuous.measurable.comp hY
  have hks : StronglyMeasurable[m] k := hk.stronglyMeasurable
  have hkBound : ∀ ω, |k ω| ≤ (√(Real.pi * (2 * regS n)))⁻¹ ^ d := by
    intro ω
    dsimp [k]
    rw [abs_of_pos (kernel_pos x (Y ω) (regR n) (s := regS n) (rescaling_reg n).2.1)]
    exact gauss_bound (x - regR n • Y ω) (rescaling_reg n).2.1
  have hc : ∀ᵐ ω ∂P, ‖k ω‖ ≤ (√(Real.pi * (2 * regS n)))⁻¹ ^ d :=
    ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hkBound ω
  have hprod : Integrable (k * U c) P :=
    ((hU c).1.integrable (by norm_num)).bdd_mul
      (Measurable.mono hk hm le_rfl).aestronglyMeasurable hc
  have hpull := condExp_mul_of_stronglyMeasurable_left hks hprod
    ((hU c).1.integrable (by norm_num))
  calc
    (∫ ω, k ω * P[U c | m] ω ∂P)
        = ∫ ω, P[k * U c | m] ω ∂P := by
          apply integral_congr_ae
          filter_upwards [hpull] with ω hω
          simp [k, hω]
    _ = ∫ ω, k ω * U c ω ∂P :=
      integral_condExp (m := m) (m₀ := m₀) (μ := P) (f := k * U c) hm
    _ = ∫ ω, X c (kernel (regR n) (regS n) x) (Y ω) ∂P := (hU c).2 n x

omit [IsProbabilityMeasure P] in
theorem conditionalScore_cost_le
    {m : MeasurableSpace Ω}
    (hU : @WeakScores d Ω m₀ P Y U) (M : Fin d → ℝ) (r : ℝ)
    (hw : ∀ c, 0 ≤ weights M (order d) c) :
    @scoreCost d Ω m₀ P M r (fun c ω => P[U c | m] ω) ≤ @scoreCost d Ω m₀ P M r U := by
  unfold scoreCost
  apply Finset.sum_le_sum
  intro c hc
  have hU_sq_norm : Integrable (fun ω => ‖U c ω‖ ^ (2 : ℝ)) P := by
    simpa [Real.norm_eq_abs, sq_abs] using (hU c).1.integrable_sq
  have hsq := integral_norm_condExp_rpow_le (m := m) (μ := P) (p := (2 : ℝ))
      (by norm_num) hU_sq_norm
  have hsq' : (∫ ω, (P[U c | m] ω) ^ 2 ∂P) ≤ ∫ ω, (U c ω) ^ 2 ∂P := by
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hnonneg : 0 ≤ weights M (order d) c / scaling r c ^ 2 :=
    div_nonneg (hw c) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left hsq' hnonneg

#print axioms conditionalScore_weakScores
#print axioms conditionalScore_cost_le
end
end Landau.Sharp
