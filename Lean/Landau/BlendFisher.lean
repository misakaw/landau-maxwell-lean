module

public import Landau.GaussianBlend

@[expose] public section

/-! Classical Fisher integrands for the Gaussian mixtures. -/

namespace Landau.Velocity.Radial
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ} {φ : Space d → ℝ} {a b t s ε η : ℝ}

def integrand (i : Fin d) (f : Space d → ℝ) (x : Space d) := (D i f x)^2 / f x

theorem mean_single (i : Fin d) (ha : 0 < a) :
    Mean volume (1/a) (integrand i (gauss a)) := by
  have hm := (mean_gauss_pair i i ha).div (a^2)
  simp only [ite_true] at hm
  have he : a/a^2 = 1/a := by field_simp
  refine (hm.change_value he).congr fun x => ?_
  have hp := gauss_pos x ha
  rw [integrand,D_gauss]
  field_simp

theorem mixing_ineq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (u v : ℝ) :
    (p*u+q*v)^2/(p+q) ≤ p*u^2+q*v^2 := by
  apply (div_le_iff₀ (add_pos hp hq)).mpr
  nlinarith only [mul_nonneg (mul_pos hp hq).le (sq_nonneg (u-v))]

namespace Blend

variable (h : Blend ε a b)
include h

theorem integrand_nonneg (i : Fin d) (x : Space d) :
    0 ≤ integrand i (two ε a b) x := div_nonneg (sq_nonneg _) (h.positive x).le

theorem pointwise (i : Fin d) (x : Space d) :
    integrand i (two ε a b) x ≤
      (1-ε)*integrand i (gauss a) x + ε*integrand i (gauss b) x := by
  have ha := gauss_pos x h.left
  have hb := gauss_pos x h.right
  rw [integrand,D_two,integrand,integrand,D_gauss,D_gauss]
  refine (mixing_ineq (mul_pos (sub_pos.mpr h.small) ha) (mul_pos h.pos hb)
    (-(x i)/a) (-(x i)/b)).trans_eq ?_
  have ha' := h.left
  have hb' := h.right
  field_simp

theorem majorant (i : Fin d) : Mean volume ((1-ε)/a + ε/b)
    (fun x => (1-ε)*integrand i (gauss a) x + ε*integrand i (gauss b) x) :=
  (((mean_single i h.left).scale (1-ε)).add ((mean_single i h.right).scale ε)).change_value
    (by ring)

theorem fisher_integrable (i : Fin d) : Integrable (integrand i (two ε a b)) := by
  have hh := two_smooth (d := d) ε a b
  have hc : Continuous (integrand i (two ε a b)) :=
    ((smooth_D i hh).continuous.pow 2).div hh.continuous (fun x => (h.positive x).ne')
  refine (h.majorant i).integrable.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (h.integrand_nonneg i x)]
  exact h.pointwise i x

theorem upper (i : Fin d) : (∫ x, integrand i (two ε a b) x) ≤ (1-ε)/a + ε/b :=
  (integral_mono (h.fisher_integrable i) (h.majorant i).integrable
    (h.pointwise i)).trans_eq (h.majorant i).value

theorem sqrt_rot (i j : Fin d) (x : Space d) :
    rot i j (sqrtDensity (two ε a b)) x = 0 := by
  have hp : 0 < sqrtDensity (two ε a b) x := Real.sqrt_pos.mpr (h.positive x)
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 2) hp).ne'
  have he := root_derivative (two_smooth (d := d) ε a b) h.positive
  rw [rot,mul_sub,mul_left_comm _ (x i),mul_left_comm _ (x j),he,he,mul_zero]
  exact rot_two _ _ _ _ _ _

theorem sqrt_mem (c : Channel d) :
    MemLp (fieldComponent (gradientOf (sqrtDensity (two ε a b))) c) 2 volume := by
  rw [field_gradientOf]
  rcases c with i|⟨i,j⟩
  · have hr : ContDiff ℝ ∞ (sqrtDensity (two (d := d) ε a b)) :=
      (two_smooth ε a b).sqrt (fun x => (h.positive x).ne')
    apply (memLp_two_iff_integrable_sq (smooth_D i hr).continuous.aestronglyMeasurable).mpr
    refine ((h.fisher_integrable i).div_const 4).congr (ae_of_all _ fun x => ?_)
    change integrand i (two ε a b) x / 4 = (D i (sqrtDensity (two ε a b)) x)^2
    rw [integrand,← root_fisher_integrand (two_smooth ε a b) h.positive]
    ring
  · have hz : rot i j (sqrtDensity (two ε a b)) = 0 := funext (h.sqrt_rot i j)
    change MemLp (rot i j _) _ _
    rw [hz]
    exact MemLp.zero

theorem fisher (hd : 2 ≤ d) :
    closedF (two (d := d) ε a b) =
      ENNReal.ofReal (∑ i : Fin d, ∫ x, integrand i (two ε a b) x) := by
  have hr : ContDiff ℝ ∞ (sqrtDensity (two (d := d) ε a b)) :=
    (two_smooth ε a b).sqrt fun x => (h.positive x).ne'
  rw [(h.isotropic d).weighted_sum hd (smooth_weak_gradient hr) h.sqrt_mem,
    (h.isotropic d).coeff hd,channels]
  simp only [componentEnergy,field_gradientOf,weights,X,direction,Direction.act,h.sqrt_rot,
    zero_pow (by decide : 2 ≠ 0),integral_zero,mul_zero,Finset.sum_const_zero,add_zero,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x =>
    root_fisher_integrand (two_smooth _ _ _) h.positive i x)

theorem finite (hd : 2 ≤ d) : closedD (two (d := d) ε a b) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (tsub_le_self : closedD (two (d := d) ε a b) ≤ closedF _)
  rw [h.fisher hd]
  exact ENNReal.ofReal_ne_top

theorem production (hd : 2 ≤ d) :
    (closedD (two (d := d) ε a b)).toReal =
      (∑ i : Fin d, ∫ x, integrand i (two ε a b) x) - d := by
  have hi := h.isotropic d
  have hf := (h.density d).F_ge_mass hd hi.toSecondMoments
  rw [closedD,ENNReal.toReal_sub_of_le hf (by rw [h.fisher hd]; exact ENNReal.ofReal_ne_top),hi.mass_one,h.fisher hd,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => integral_nonneg (h.integrand_nonneg i)),
    ENNReal.toReal_ofReal (by positivity),one_pow,mul_one]

end Blend
end
end Landau.Velocity.Radial
