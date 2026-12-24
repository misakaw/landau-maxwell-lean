module

public import Landau.Closed
public import Landau.ClipBound

@[expose] public section

/-! Exact reduction of the two-particle quadratic form to the velocity graph. -/

namespace Landau.Velocity
open MeasureTheory Angular Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} (x v : Space d) (i j : Fin d)

def vdot (x v : Space d) := ∑ i, x i * v i

def skewField (x v : Space d) (i j : Fin d) := x i * v j - x j * v i

theorem tensor_dot :
    tensorForm x v = (r2 x*r2 v - (vdot x v)^2) / order d := by
  have he (i j : Fin d) :
      tensor x i j * (v i * v j) =
        ((if i = j then r2 x * (v i)^2 else 0) - x i*v i*(x j*v j)) / order d := by
    unfold tensor
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      ring
    · simp only [h,ite_false]
      ring
  unfold tensorForm
  simp only [he,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,← Finset.mul_sum,← Finset.sum_mul]
  unfold vdot r2
  ring

theorem tensorForm_nonneg (hd : 2 ≤ d) : 0 ≤ tensorForm x v := by
  rw [tensor_dot]
  exact div_nonneg (sub_nonneg.mpr (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)) (order_pos hd).le

theorem tensor_skew :
    tensorForm x v = (1/order d)*half (fun i j => (skewField x v i j)^2) := by
  have hs (i j : Fin d) :
      skewField x v i j ^ 2 =
        x i^2 * v j^2 + v i^2 * x j^2 - 2 * (x i * v i) * (x j * v j) := by
    unfold skewField
    ring
  rw [tensor_dot]
  simp only [half,hs,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul]
  unfold r2 vdot
  ring

def channelField (x v : Space d) : Channel d → ℝ
  | .inl i => v i
  | .inr (i,j) => skewField x v i j

def fieldComponent (G : VectorField d) (c : Channel d) (x : Space d) := channelField x (G x) c

variable {μ : Measure (Space d)}

theorem Standard.mean_tensorForm (h : Standard μ) :
    Mean μ (∑ c, weights (diffusivity μ) (order d) c * channelField x v c ^ 2)
      (fun y => tensorForm (x-y) v) := by
  have he := Mean.univ fun i => Mean.univ fun j => (h.mean_tensor i j x).scale (v i * v j)
  rw [sum_weights]
  refine (he.change_value ?_).congr ?_
  · simp only [channelField,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [← tensor_skew]
    unfold tensorForm
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact fun _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem Standard.cost_at (h : Standard μ) (hd : 2 ≤ d) :
    (∫⁻ y, ENNReal.ofReal (tensorForm (x-y) v) ∂μ) =
    ENNReal.ofReal (∑ c, weights (diffusivity μ) (order d) c * channelField x v c ^ 2) := by
  have hu := h.mean_tensorForm x v
  rw [← ofReal_integral_eq_lintegral_ofReal hu.integrable
    (ae_of_all _ fun _ => tensorForm_nonneg _ _ hd),hu.value]

theorem ae_coord_ne (ha : μ ≪ volume) (b : ℝ) : ∀ᵐ y ∂μ, y i ≠ b := by
  rw [ae_iff]
  apply ha
  simp only [ne_eq,not_not]
  exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i b

theorem Standard.diagonal_pos (h : Standard μ) (ha : μ ≪ volume) :
    0 < diagonal μ i := by
  let _ := h.prob
  have hi := h.mean_second i
  have hn := h.diag_nonneg i
  refine lt_of_le_of_ne hn fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi.integrable).mp
    (hi.value.trans he.symm)
  obtain ⟨x,hx,hx'⟩ := ((ae_coord_ne i ha 0).and hz).exists
  exact hx (sq_eq_zero_iff.mp hx')

theorem Standard.diffusivity_pos (h : Standard μ) (hd : 2 ≤ d) (ha : μ ≪ volume) :
    0 < diffusivity μ i := by
  have hj : ∃ j : Fin d, i ≠ j := by
    by_cases hh : i.val = 0
    · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff,hh]⟩
    · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff,hh]⟩
  obtain ⟨j,hij⟩ := hj
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := diagonal μ)
    (Finset.subset_univ ({i,j} : Finset (Fin d))) (fun k _ _ => h.diag_nonneg k)
  rw [Finset.sum_pair hij,h.trace] at hs
  exact div_pos (by linarith [h.diagonal_pos j ha]) (order_pos hd)

theorem Standard.weights_pos (h : Standard μ) (hd : 2 ≤ d) (ha : μ ≪ volume)
    (c : Channel d) : 0 < weights (diffusivity μ) (order d) c := by
  rcases c with k|⟨k,l⟩
  · exact h.diffusivity_pos k hd ha
  · exact div_pos one_pos (mul_pos (by norm_num) (order_pos hd))

end
end Landau.Velocity
