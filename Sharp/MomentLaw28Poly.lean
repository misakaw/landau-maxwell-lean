module
public import Sharp.MomentLaw28Exp
public import Sharp.Poly28Operator
@[expose] public section

namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Dual

variable {d : ℕ}

/-- A polynomial in the degree filtration has at most the corresponding
power growth in the squared radius. -/
theorem Poly.growthBound {n : ℕ} {f : Space d → ℝ} (h : Poly n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C*(1+r2 x)^n := by
  induction h with
  | const k a =>
      refine ⟨|a|,abs_nonneg a,fun x => ?_⟩
      have hx : 1 ≤ 1+r2 x := by linarith [r2_nonneg x]
      have hp : 1 ≤ (1+r2 x)^k := one_le_pow₀ hx
      simpa [Real.norm_eq_abs] using (mul_le_mul_of_nonneg_left hp (abs_nonneg a))
  | @add k f g hf hg hfa hfb =>
      rcases hfa with ⟨A,hA,hAb⟩
      rcases hfb with ⟨B,hB,hBb⟩
      refine ⟨A+B,add_nonneg hA hB,fun x => ?_⟩
      calc
        ‖f x+g x‖ ≤ ‖f x‖+‖g x‖ := norm_add_le _ _
        _ ≤ A*(1+r2 x)^k+B*(1+r2 x)^k := add_le_add (hAb x) (hBb x)
        _ = (A+B)*(1+r2 x)^k := by ring
  | @smul a k f hf hfa =>
      rcases hfa with ⟨A,hA,hAb⟩
      refine ⟨‖a‖*A,mul_nonneg (norm_nonneg a) hA,fun x => ?_⟩
      calc
        ‖a*f x‖ = ‖a‖*‖f x‖ := norm_mul _ _
        _ ≤ ‖a‖*(A*(1+r2 x)^k) := mul_le_mul_of_nonneg_left (hAb x) (norm_nonneg a)
        _ = (‖a‖*A)*(1+r2 x)^k := by ring
  | @step k f hf hfa =>
      rcases hfa with ⟨A,hA,hAb⟩
      refine ⟨A,hA,fun x => ?_⟩
      have hx : 1 ≤ 1+r2 x := by linarith [r2_nonneg x]
      have hp : (1+r2 x)^k ≤ (1+r2 x)^(k+1) := by
        rw [pow_succ]
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hx
            (pow_nonneg (show 0 ≤ 1+r2 x by linarith [r2_nonneg x]) k))
      exact (hAb x).trans (mul_le_mul_of_nonneg_left hp hA)
  | @coord j k f hf hfa =>
      rcases hfa with ⟨A,hA,hAb⟩
      refine ⟨A,hA,fun x => ?_⟩
      have hx0 : 0 ≤ 1+r2 x := by linarith [r2_nonneg x]
      have hcoord : ‖x j‖ ≤ 1+r2 x := by
        rw [Real.norm_eq_abs]
        exact coord_bound j x
      calc
        ‖x j*f x‖ = ‖x j‖*‖f x‖ := norm_mul _ _
        _ ≤ (1+r2 x)*(A*(1+r2 x)^k) :=
          mul_le_mul hcoord (hAb x) (norm_nonneg _) hx0
        _ = A*(1+r2 x)^(k+1) := by rw [pow_succ]; ring

/-- Every polynomial test is integrable for the actual tagged law, at every
nonnegative time. The sole tail input is the verified exp-square moment. -/
theorem Poly.tagLaw_integrable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {z : Space d}
    {n : ℕ} {f : Space d → ℝ} (hf : Poly n f) (hd : 2 ≤ d)
    (hμ : Standard μ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable f (tagLaw μ z 1 t) := by
  obtain ⟨C,hC,hgrowth⟩ := hf.growthBound
  let δ : ℝ := min 1 (1/(4*((n:ℝ)+1)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδn : δ ≤ 1/(4*((n:ℝ)+1)) := min_le_right _ _
  have hδinv : 1 ≤ δ⁻¹ := by
    by_contra hn
    have hlt : δ⁻¹ < 1 := lt_of_not_ge hn
    have hm := mul_lt_mul_of_pos_right hlt hδ
    rw [inv_mul_cancel₀ hδ.ne'] at hm
    nlinarith
  have hnδ : (n:ℝ)*δ ≤ 1/4 := by
    have htmp := mul_le_mul_of_nonneg_left hδn (Nat.cast_nonneg n)
    have hbound : (n:ℝ)*(1/(4*((n:ℝ)+1))) ≤ 1/4 := by
      rw [one_div]
      field_simp
      nlinarith
    exact htmp.trans hbound
  have hpoint (x : Space d) :
      ‖f x‖ ≤ (C*δ⁻¹^n)*Real.exp ((1/4:ℝ)*r2 x) := by
    have hr : 0 ≤ r2 x := r2_nonneg x
    have hbase : 1+r2 x ≤ δ⁻¹*Real.exp (δ*r2 x) := by
      have he := Real.add_one_le_exp (δ*r2 x)
      have hmul := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hδ.le)
      calc
        1+r2 x ≤ δ⁻¹+r2 x := by nlinarith [hδinv]
        _ = δ⁻¹*(δ*r2 x)+δ⁻¹*1 := by
          field_simp [hδ.ne']
          ring
        _ ≤ δ⁻¹*Real.exp (δ*r2 x) := by simpa [mul_add] using hmul
    have hpower : (1+r2 x)^n ≤ δ⁻¹^n*Real.exp (((n:ℝ)*δ)*r2 x) := by
      calc
        (1+r2 x)^n ≤ (δ⁻¹*Real.exp (δ*r2 x))^n :=
          pow_le_pow_left₀ (by positivity) hbase n
        _ = δ⁻¹^n*Real.exp (((n:ℝ)*δ)*r2 x) := by
          rw [mul_pow,← Real.exp_natCast_mul]
          congr 1
          ring
    have hexp : Real.exp (((n:ℝ)*δ)*r2 x) ≤ Real.exp ((1/4:ℝ)*r2 x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hnδ hr)
    calc
      ‖f x‖ ≤ C*(1+r2 x)^n := hgrowth x
      _ ≤ C*(δ⁻¹^n*Real.exp (((n:ℝ)*δ)*r2 x)) :=
        mul_le_mul_of_nonneg_left hpower hC
      _ = (C*δ⁻¹^n)*Real.exp (((n:ℝ)*δ)*r2 x) := by ring
      _ ≤ (C*δ⁻¹^n)*Real.exp ((1/4:ℝ)*r2 x) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (by positivity))
  have hdom : Integrable
      (fun x : Space d => (C*δ⁻¹^n)*Real.exp ((1/4:ℝ)*r2 x)) (tagLaw μ z 1 t) :=
    (MomentLaw28.expSquare_integrable hd hμ ht).const_mul (C*δ⁻¹^n)
  exact hdom.mono' hf.smooth.continuous.aestronglyMeasurable
    (ae_of_all _ hpoint)

end Dual
end
end Landau.Sharp
