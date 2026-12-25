module
public import Sharp.LineMoment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



theorem cell_gibbs {f a b c : ℝ} (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    f*Real.log a + f*Real.log b ≤
    f*Real.log f + f*Real.log c + (a*b)/c - f := by
  have h := Real.log_le_sub_one_of_pos (show 0 < a*b/c/f by positivity)
  rw [Real.log_div (by positivity) hf.ne',Real.log_div (by positivity) hc.ne',
    Real.log_mul ha.ne' hb.ne'] at h
  have he := mul_le_mul_of_nonneg_right h hf.le
  rw [sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hf.ne'] at he
  linarith only [he]

variable {P Q : Measure ℝ}

theorem entropy_row [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : ℝ → ℝ → ℝ) (A : ℝ → ℝ) (hA : ∀ x, A x = ∫ y, f x y ∂Q)
    (hi : Integrable (fun z : ℝ × ℝ => f z.1 z.2 * Real.log (A z.1)) (P.prod Q)) :
    (∫ z : ℝ × ℝ, f z.1 z.2 * Real.log (A z.1) ∂P.prod Q) =
      ∫ x, A x * Real.log (A x) ∂P := by
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [integral_mul_const,← hA x]

theorem entropy_column [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (hB : ∀ y, B y = ∫ x, f x y ∂P)
    (hi : Integrable (fun z : ℝ × ℝ => f z.1 z.2 * Real.log (B z.2)) (P.prod Q)) :
    (∫ z : ℝ × ℝ, f z.1 z.2 * Real.log (B z.2) ∂P.prod Q) =
      ∫ y, B y * Real.log (B y) ∂Q := by
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [integral_mul_const,← hB y]

theorem gibbs_average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f A B : Ω → ℝ} {c : ℝ}
    (hf : ∀ z, 0 < f z) (ha : ∀ z, 0 < A z) (hb : ∀ z, 0 < B z) (hc : 0 < c)
    (hi : Integrable f μ) (hI : Integrable (fun z => f z*Real.log (f z)) μ)
    (hA : Integrable (fun z => f z*Real.log (A z)) μ)
    (hB : Integrable (fun z => f z*Real.log (B z)) μ)
    (hC : Integrable (fun z => A z*B z) μ)
    (h₁ : (∫ z, f z ∂μ) = c) (h₂ : (∫ z, A z*B z ∂μ) = c*c) :
    (∫ z, f z*Real.log (A z) ∂μ) + (∫ z, f z*Real.log (B z) ∂μ) ≤
      (∫ z, f z*Real.log (f z) ∂μ) + c*Real.log c := by
  have hK := hi.mul_const (Real.log c)
  have hj := hC.div_const c
  have h := integral_mono (hA.add hB) (((hI.add hK).add hj).sub hi)
    (fun z => cell_gibbs (hf z) (ha z) (hb z) hc)
  rw [integral_sub' ((hI.add hK).add hj) hi,integral_add' (hI.add hK) hj,
    integral_add' hI hK,integral_add' hA hB,integral_mul_const,integral_div,
    h₁,h₂,mul_div_cancel_right₀ _ hc.ne'] at h
  linarith only [h]

end
end Landau.Sharp
