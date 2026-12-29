module
public import Sharp.Flex29Core
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sway
open Flex AngleMix
variable {d : ℕ}
variable {n : ℕ} {w : Fin n → ℝ}

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

theorem square_sum {f a b : ι → ℝ} (hw : ∀ i, 0 ≤ p i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hf : ∀ i, (f i)^2 ≤ a i*b i) :
    (∑ i, p i*f i)^2 ≤ (∑ i, p i*a i)*(∑ i, p i*b i) := by
  let x (i : ι) := Real.sqrt (p i*a i)
  let y (i : ι) := Real.sqrt (p i*b i)
  have hx (i : ι) : (x i)^2 = p i*a i := Real.sq_sqrt (mul_nonneg (hw i) (ha i))
  have hy (i : ι) : (y i)^2 = p i*b i := Real.sq_sqrt (mul_nonneg (hw i) (hb i))
  have hh : |∑ i, p i*f i| ≤ ∑ i, x i*y i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs,mul_pow,mul_pow,hx,hy]
    exact (mul_le_mul_of_nonneg_left (hf i) (sq_nonneg (p i))).trans_eq (by ring)
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simp only [hx,hy] at ht
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hh) |>.mpr hh).trans ht


theorem travel {F G : ℝ → ℝ} {s t m A B : ℝ}
    (hst : s ≤ t) (hm : 0 ≤ m) (ha : 0 ≤ A) (hb : 0 ≤ B) (h₀ : F s ≤ A)
    (h : ∀ x ∈ Icc s t, HasDerivAt F (G x - m*F x) x)
    (hG : ∀ x ∈ Icc s t, G x ≤ B) :
    F t ≤ A + B*(t-s) := by
  let K (x : ℝ) := Real.exp (m*x)*(F x-(A+B*(x-s)))
  let R (x : ℝ) := Real.exp (m*x)*(G x-B-m*(A+B*(x-s)))
  have hd (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt K (R x) x := by
    have he := ((hasDerivAt_id' x).const_mul m).exp
    have hl := (((hasDerivAt_id' x).sub_const s).const_mul B).const_add A
    apply (he.mul ((h x hx).sub hl)).congr_deriv
    dsimp [R]
    ring
  have hh : AntitoneOn K (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have hi := interior_subset hx
    rw [(hd x hi).deriv]
    have h₁ : 0 ≤ x-s := sub_nonneg.mpr hi.1
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr ((sub_nonpos.mpr (hG x hi)).trans (by positivity)))
  have h₁ : K t ≤ 0 := (hh (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst).trans
    (by simpa only [K,sub_self,mul_zero,add_zero] using
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (m*s)).le (sub_nonpos.mpr h₀))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₁ (Real.exp_pos _))

#print axioms travel
#print axioms square_sum

end Sway
end
end Landau.Sharp
