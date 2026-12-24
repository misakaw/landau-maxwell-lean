module

public import Landau.FourierFlux

@[expose] public section

/-! Integration by parts and a two-dimensional Cauchy--Schwarz bound for adjacent modes. -/
namespace Landau.Fourier
open MeasureTheory Set Filter Topology Landau.Velocity
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {u v : Field}

theorem pair_integral (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (cu : ∀ i, Continuous (fun x => fderiv ℝ u x (e i)))
    (cv : ∀ i, Continuous (fun x => fderiv ℝ v x (e i)))
    (iu : MemLp u 2 volume) (iv : MemLp v 2 volume)
    (ip : MemLp (plusOp u) 2 volume) (iq : MemLp (minusOp v) 2 volume) :
    (∫ x, (u x * star (minusOp v x)).re) = -∫ x, (plusOp u x * star (v x)).re := by
  have h₁ : Integrable (fun x => (plusOp u x * star (v x)).re) :=
    Complex.reCLM.integrable_comp (ip.integrable_mul iv.star)
  have h₂ : Integrable (fun x => (u x * star (minusOp v x)).re) :=
    Complex.reCLM.integrable_comp (iu.integrable_mul iq.star)
  have he := (prod_vanish hu hv cu cv iu iv).integral_zero (h₁.add h₂)
  rw [integral_add h₁ h₂] at he
  linarith

theorem pair_bound (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (cu : ∀ i, Continuous (fun x => fderiv ℝ u x (e i)))
    (cv : ∀ i, Continuous (fun x => fderiv ℝ v x (e i)))
    (iu : MemLp u 2 volume) (iv : MemLp v 2 volume)
    (ip : MemLp (plusOp u) 2 volume) (iq : MemLp (minusOp v) 2 volume) :
    |∫ x, (u x * star (minusOp v x)).re| ≤
      Real.sqrt ((∫ x, ‖plusOp u x‖ ^ 2) * ∫ x, ‖v x‖ ^ 2) := by
  rw [pair_integral hu hv cu cv iu iv ip iq,abs_neg,← Real.norm_eq_abs]
  have hi : Integrable (fun x => ‖plusOp u x‖ * ‖v x‖) := ip.norm.integrable_mul iv.norm
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)).trans
    (integral_pairing_cauchy volume _ _ (ae_of_all _ fun x => norm_nonneg _)
      (ae_of_all _ fun x => norm_nonneg _) ip.norm iv.norm)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_star])

theorem conj_plus (hu : Differentiable ℝ u) :
    plusOp (fun x => star (u x)) = fun x => star (minusOp u x) := by
  funext x
  unfold plusOp minusOp
  rw [conjugate_D hu,conjugate_D hu]
  simp only [Complex.star_def,map_sub,map_mul,Complex.conj_I]
  ring

theorem conj_minus (hu : Differentiable ℝ u) :
    minusOp (fun x => star (u x)) = fun x => star (plusOp u x) := by
  funext x
  unfold plusOp minusOp
  rw [conjugate_D hu,conjugate_D hu]
  simp only [Complex.star_def,map_add,map_mul,Complex.conj_I]
  ring

theorem pair_bound_minus (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (cu : ∀ i, Continuous (fun x => fderiv ℝ u x (e i)))
    (cv : ∀ i, Continuous (fun x => fderiv ℝ v x (e i)))
    (iu : MemLp u 2 volume) (iv : MemLp v 2 volume)
    (ip : MemLp (minusOp u) 2 volume) (iq : MemLp (plusOp v) 2 volume) :
    |∫ x, (u x * star (plusOp v x)).re| ≤
      Real.sqrt ((∫ x, ‖minusOp u x‖ ^ 2) * ∫ x, ‖v x‖ ^ 2) := by
  have he := pair_bound (conjugate_diff hu) (conjugate_diff hv)
    (fun i => by simp_rw [conjugate_D hu]; exact (cu i).star)
    (fun i => by simp_rw [conjugate_D hv]; exact (cv i).star)
    iu.star iv.star (by rw [conj_plus hu]; exact ip.star)
    (by rw [conj_minus hv]; exact iq.star)
  rw [conj_minus hv,conj_plus hu] at he
  have hs (x y : ℂ) : (star x * star (star y)).re = (x * star y).re := by
    rw [← star_mul',Complex.star_def,Complex.conj_re]
  simp only [norm_star,hs] at he
  exact he

end
end Landau.Fourier
