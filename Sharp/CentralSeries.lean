module
public import Sharp.BridgeScales
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def centralTerm (τ ξ : ℝ) : ℝ := Real.log (1+τ*ξ^2) / 2
def centralSum (a : ℕ → ℝ) (ξ : ℝ) : ℝ := ∑' n, centralTerm (a n) ξ

theorem central_bounds {τ : ℝ} (ht : 0 ≤ τ) (ξ : ℝ) :
    0 ≤ centralTerm τ ξ ∧ centralTerm τ ξ ≤ τ * ξ^2 / 2 := by
  unfold centralTerm
  have hu : 0 ≤ τ * ξ^2 := by positivity
  refine ⟨div_nonneg (Real.log_nonneg (le_add_of_nonneg_right hu)) (by norm_num), ?_⟩
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+τ*ξ^2 by positivity)]

variable {a : ℕ → ℝ}

theorem central_summable (ha : JumpScales a) (ξ : ℝ) :
    Summable (fun n => centralTerm (a n) ξ) :=
  Summable.of_nonneg_of_le (fun n => (central_bounds (ha.nonneg n) ξ).1)
    (fun n => (central_bounds (ha.nonneg n) ξ).2)
    ((ha.summable.mul_right (ξ^2)).div_const 2)

theorem central_sum_bounds (ha : JumpScales a) (ξ : ℝ) :
    0 ≤ centralSum a ξ ∧ centralSum a ξ ≤ (∑' n, a n) * ξ^2 / 2 := by
  refine ⟨tsum_nonneg fun n => (central_bounds (ha.nonneg n) ξ).1, ?_⟩
  have h := (central_summable ha ξ).tsum_le_tsum
    (fun n => (central_bounds (ha.nonneg n) ξ).2)
    ((ha.summable.mul_right (ξ^2)).div_const 2)
  rwa [tsum_div_const, tsum_mul_right] at h

theorem central_at_zero (ha : JumpScales a) : ContinuousAt (centralSum a) 0 := by
  unfold ContinuousAt
  rw [show centralSum a 0 = 0 by simp [centralSum, centralTerm]]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun ξ : ℝ => (∑' n, a n)*ξ^2/2) ?_
    (fun ξ => (central_sum_bounds ha ξ).1) (fun ξ => (central_sum_bounds ha ξ).2)
  simpa using (show Continuous (fun ξ : ℝ => (∑' n, a n)*ξ^2/2) by fun_prop).tendsto 0

theorem central_factor {τ : ℝ} (ht : 0 ≤ τ) (ξ : ℝ) :
    ((Real.sqrt (1+τ*ξ^2) : ℝ) : ℂ)⁻¹ = Complex.exp (-(centralTerm τ ξ : ℂ)) := by
  have hp : 0 < 1+τ*ξ^2 := by positivity
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg]
  unfold centralTerm
  rw [← Real.log_sqrt hp.le, Real.exp_log (Real.sqrt_pos.2 hp), Complex.ofReal_inv]

theorem central_series (ha : JumpScales a)
    (h : ∀ n, ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      ∀ ξ : ℝ, charFun P ξ = ((Real.sqrt (1+a n*ξ^2) : ℝ) : ℂ)⁻¹) (q : ℕ) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      ∀ ξ, charFun P ξ = Complex.exp (-(q:ℂ) * (centralSum a ξ : ℂ)) := by
  have hf : ∀ N : ℕ, ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      ∀ ξ, charFun P ξ =
      Complex.exp (-((∑ n ∈ Finset.range N, centralTerm (a n) ξ : ℝ) : ℂ)) := by
    intro N
    induction N with
    | zero =>
      exact ⟨Measure.dirac 0, inferInstance, fun ξ => by simp [charFun_dirac]⟩
    | succ n ih =>
      obtain ⟨P,hP,hp⟩ := ih
      obtain ⟨Q,hQ,hq⟩ := h n
      refine ⟨P ∗ Q, inferInstance, fun ξ => ?_⟩
      rw [charFun_conv, hp, hq, central_factor (ha.nonneg n), Finset.sum_range_succ,
        Complex.ofReal_add, neg_add, Complex.exp_add]
  choose P hp hc using hf
  obtain ⟨B,hB,hb⟩ := char_limit_exists
    (g := fun ξ => Complex.exp (-(centralSum a ξ : ℂ)))
    (Complex.continuous_exp.continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.comp (central_at_zero ha)).neg) P hp
    (fun ξ => by
      simp_rw [hc]
      exact (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _
        |>.comp (central_summable ha ξ).hasSum.tendsto_sum_nat).neg))
  obtain ⟨Q,hQ,hq⟩ := jump_power B q
  exact ⟨Q, hQ, fun ξ => by rw [hq, hb, ← Complex.exp_natCast_mul, neg_mul, mul_neg]⟩


end
end Landau.Sharp
