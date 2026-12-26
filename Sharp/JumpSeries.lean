module
public import Sharp.CompoundJump
public import Sharp.LevyExistence
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Positive magnitude of the exponent for a single mode. -/
def jumpTerm (τ ξ : ℝ) : ℝ := τ * ξ^2 / (1 + τ * ξ^2) / 2

def jumpSum (a : ℕ → ℝ) (ξ : ℝ) := ∑' n, jumpTerm (a n) ξ

def jumpExponent (a : ℕ → ℝ) (ξ : ℝ) : ℂ := -(jumpSum a ξ : ℂ)

structure JumpScales (a : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ a n
  summable : Summable a

variable {a : ℕ → ℝ}

theorem jumpTerm_bounds {τ : ℝ} (ht : 0 ≤ τ) (ξ : ℝ) :
    0 ≤ jumpTerm τ ξ ∧ jumpTerm τ ξ ≤ τ * ξ^2 / 2 := by
  unfold jumpTerm
  have hu : 0 ≤ τ * ξ^2 := by positivity
  exact ⟨by positivity, div_le_div_of_nonneg_right
    (div_le_self hu (le_add_of_nonneg_right hu)) (by norm_num)⟩

theorem jump_summable (ha : JumpScales a) (ξ : ℝ) :
    Summable (fun n => jumpTerm (a n) ξ) :=
  Summable.of_nonneg_of_le (fun n => (jumpTerm_bounds (ha.nonneg n) ξ).1)
    (fun n => (jumpTerm_bounds (ha.nonneg n) ξ).2)
    ((ha.summable.mul_right (ξ^2)).div_const 2)

theorem jump_bounds (ha : JumpScales a) (ξ : ℝ) :
    0 ≤ jumpSum a ξ ∧ jumpSum a ξ ≤ (∑' n, a n) * ξ^2 / 2 := by
  refine ⟨tsum_nonneg fun n => (jumpTerm_bounds (ha.nonneg n) ξ).1, ?_⟩
  have h := (jump_summable ha ξ).tsum_le_tsum
    (fun n => (jumpTerm_bounds (ha.nonneg n) ξ).2)
    ((ha.summable.mul_right (ξ^2)).div_const 2)
  rwa [tsum_div_const, tsum_mul_right] at h

theorem jump_at_zero (ha : JumpScales a) : ContinuousAt (jumpExponent a) 0 := by
  have h0 : jumpSum a 0 = 0 := by simp [jumpSum, jumpTerm]
  have hc : ContinuousAt (jumpSum a) 0 := by
    unfold ContinuousAt
    rw [h0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun ξ : ℝ => (∑' n, a n)*ξ^2/2) ?_
      (fun ξ => (jump_bounds ha ξ).1) (fun ξ => (jump_bounds ha ξ).2)
    simpa using (show Continuous (fun ξ : ℝ => (∑' n, a n)*ξ^2/2) by fun_prop).tendsto 0
  exact (Complex.continuous_ofReal.continuousAt.comp hc).neg

theorem exponent_add {ψ φ : ℝ → ℂ} (hψ : ExponentLaws ψ) (hφ : ExponentLaws φ) :
    ExponentLaws (fun ξ => ψ ξ + φ ξ) := by
  intro h hh
  obtain ⟨P, hP, hp⟩ := hψ h hh
  obtain ⟨Q, hQ, hq⟩ := hφ h hh
  exact ⟨P ∗ Q, inferInstance, fun ξ => by
    rw [charFun_conv, hp, hq, mul_add, Complex.exp_add]⟩

theorem jump_laws (ha : JumpScales a)
    (hm : ∀ n, ExponentLaws (fun ξ => -(jumpTerm (a n) ξ : ℂ))) :
    ExponentLaws (jumpExponent a) := by
  have hf : ∀ N : ℕ, ExponentLaws (fun ξ =>
      -((∑ n ∈ Finset.range N, jumpTerm (a n) ξ : ℝ) : ℂ)) := by
    intro N
    induction N with
    | zero =>
      intro h _
      exact ⟨Measure.dirac 0, inferInstance, fun ξ => by simp [charFun_dirac]⟩
    | succ n ih =>
      simpa only [Finset.sum_range_succ, Complex.ofReal_add, neg_add] using
        exponent_add ih (hm n)
  intro h hh
  choose P hp hc using fun N => hf N h hh
  apply char_limit_exists (g := fun ξ => Complex.exp (h * jumpExponent a ξ))
    (Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (jump_at_zero ha))) P hp
  intro ξ
  simp_rw [hc]
  exact (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _
    |>.comp (jump_summable ha ξ).hasSum.tendsto_sum_nat).neg.const_mul (h : ℂ))


end
end Landau.Sharp
