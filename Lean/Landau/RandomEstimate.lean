module

public import Landau.SampleFlow

@[expose] public section

/-! Mean-square transfer from deterministic starts to a random initial
condition. The only moment of its law used here is the second one. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure (Space d)}
  {F : Ω → Space d → Space d} {ε : ℝ}

def meanConstant (d : ℕ) := 2 * (1 + (d:ℝ)*4)

theorem meanConstant_pos (d : ℕ) : 0 < meanConstant d := by unfold meanConstant; positivity

theorem frame_int
    (h₀ : Integrable (fun w => r2 (F w 0)) P ∧ (∫ w, r2 (F w 0) ∂P) ≤ ε)
    (hi : ∀ i, Integrable (fun w => r2 (F w (e i))) P ∧ (∫ w, r2 (F w (e i)) ∂P) ≤ ε) :
    Integrable (fun w => frameCost (F w)) P ∧
      (∫ w, frameCost (F w) ∂P) ≤ meanConstant d * ε := by
  let Y i w := 2 * (r2 (F w (e i)) + r2 (F w 0))
  have hy (i) : Integrable (Y i) P := ((hi i).1.add h₀.1).const_mul _
  have hb (i) : (∫ w, Y i w ∂P) ≤ 4*ε := by
    unfold Y
    rw [integral_const_mul,integral_add (hi i).1 h₀.1]
    linarith [(hi i).2,h₀.2]
  have hz := integrable_finsetSum Finset.univ fun i _ => hy i
  refine ⟨(h₀.1.add hz).const_mul 2,?_⟩
  change (∫ w, 2 * (r2 (F w 0) + ∑ i, Y i w) ∂P) ≤ _
  rw [integral_const_mul,integral_add h₀.1 hz,integral_finsetSum _ fun i _ => hy i]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add h₀.2 (Finset.sum_le_sum fun i _ => hb i)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,meanConstant]
  ring

theorem random_int [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hμ : SecondMoments μ) (hm : Measurable (Function.uncurry F))
    (ha : ∀ w, Aff (F w))
    (h₀ : Integrable (fun w => r2 (F w 0)) P ∧ (∫ w, r2 (F w 0) ∂P) ≤ ε)
    (hi : ∀ i, Integrable (fun w => r2 (F w (e i))) P ∧ (∫ w, r2 (F w (e i)) ∂P) ≤ ε) :
    Integrable (fun p => r2 (F p.1 p.2)) (P.prod μ) ∧
      (∫ p, r2 (F p.1 p.2) ∂P.prod μ) ≤
        (meanConstant d * ε) * (∫ z, weight z ∂μ) := by
  have h := frame_int h₀ hi
  have hp := h.1.mul_prod (integrable_weight hμ)
  have hb (p : Ω × Space d) : r2 (F p.1 p.2) ≤ frameCost (F p.1) * weight p.2 :=
    (ha p.1).frame_bound p.2
  have hx : Integrable (fun p => r2 (F p.1 p.2)) (P.prod μ) :=
    hp.mono' (smooth_r2.continuous.measurable.comp hm).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (r2_nonneg _)]; exact hb p)
  refine ⟨hx,(integral_mono hx hp hb).trans ?_⟩
  rw [integral_prod_mul (fun w => frameCost (F w)) weight]
  exact mul_le_mul_of_nonneg_right h.2 (integral_nonneg fun x => (weight_pos x).le)

theorem random_tolerance (μ : Measure (Space d)) (he : 0 < ε) :
    ∃ η > 0, (meanConstant d * η) * (∫ z, weight z ∂μ) < ε := by
  let C := ∫ z, weight z ∂μ
  have hp : 0 ≤ C := integral_nonneg fun x => (weight_pos x).le
  have hK := meanConstant_pos d
  let η := ε / meanConstant d / (1+C)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  calc
    _ < meanConstant d * η * (1+C) := mul_lt_mul_of_pos_left
      (lt_add_of_pos_left _ zero_lt_one) (by positivity)
    _ = ε := by unfold η; field_simp

end
end Landau.Velocity.Walk
