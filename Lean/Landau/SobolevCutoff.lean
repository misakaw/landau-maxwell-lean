module

public import Landau.EndpointLimit
public import Landau.Isotropic
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

@[expose] public section

/-!
# Uniform Sobolev estimate for cutoffs

One derivative of the density in L¹ is sufficient. This also covers d=2.
The volume and the Fréchet norm are those of the ambient coordinate space.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {f : Space d → ℝ} {C L p B : ℝ}

structure BVBound (f : Space d → ℝ) (C : ℝ) : Prop extends Density f where
  smooth : ContDiff ℝ ∞ f
  unit : (∫ x, f x) ≤ 1
  der : ∀ i, Integrable (D i f)
  bound : ∀ i, (∫ x, |D i f x|) ≤ C

structure PowerControl (f : Space d → ℝ) (p L : ℝ) : Prop where
  integrable : Integrable (fun x => f x ^ p)
  bound : (∫ x, f x ^ p) ≤ L

theorem norm_fderiv_bound (f : Space d → ℝ) (x : Space d) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, |D i f x| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro y
  have he : fderiv ℝ f x y = ∑ i, y i * D i f x := by
    simpa only [smul_eq_mul,ContinuousLinearMap.coe_coe,D] using
      (expand_linear (fderiv ℝ f x).toLinearMap y).symm
  rw [he,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul,mul_comm,Real.norm_eq_abs (D i f x)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (abs_nonneg _)

theorem BVBound.truncated (h : BVBound f C) (hB : 0 ≤ B)
    (hb : ∀ (i : Fin d) n x, |D i (cut n) x| ≤ B) (n : ℕ) :
    (∫⁻ x, ‖fderiv ℝ (fun y => f y * cut n y) x‖ₑ) ≤ ENNReal.ofReal (d*(C+B)) := by
  let g (i : Fin d) (x : Space d) := |D i f x| + f x * B
  have hi (i : Fin d) : Integrable (g i) := (h.der i).abs.add (h.integrable.mul_const B)
  have hp (i : Fin d) (x : Space d) : 0 ≤ g i x :=
    add_nonneg (abs_nonneg _) (mul_nonneg (h.nonneg _) hB)
  have hm (i : Fin d) : (∫ x, g i x) ≤ C+B := by
    unfold g
    rw [integral_add (h.der i).abs (h.integrable.mul_const B),integral_mul_const]
    exact add_le_add (h.bound i) (mul_le_of_le_one_left hB h.unit)
  have hj : Integrable (fun x => ∑ i, g i x) := integrable_finsetSum _ fun i _ => hi i
  have hu : (∫ x, ∑ i, g i x) ≤ d*(C+B) := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hm i).trans_eq (by simp [mul_add])
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hu)
  rw [ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun x => Finset.sum_nonneg
    (fun i _ => hp i x))]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  refine (norm_fderiv_bound _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [D_mul i x h.smooth (smooth_cut n)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (show 0 ≤ cut n x from bump.nonneg)]
    exact mul_le_of_le_one_right (abs_nonneg _) bump.le_one
  · rw [abs_mul,abs_of_nonneg (h.nonneg x)]
    exact mul_le_mul_of_nonneg_left (hb _ _ _) (h.nonneg _)

theorem BVBound.truncated_power (h : BVBound f C) (hB : 0 ≤ B)
    (hb : ∀ (i : Fin d) n x, |D i (cut n) x| ≤ B)
    (hp : Real.HolderConjugate d p) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((f x * cut n x)^p)) ≤
      (lintegralPowLePowLIntegralFDerivConst (volume : Measure (Space d)) p : ℝ≥0∞) *
      (ENNReal.ofReal (d*(C+B)))^p := by
  have hp' : Real.HolderConjugate (Module.finrank ℝ (Space d)) p := by
    simpa only [Space,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hp
  have hc : ContDiff ℝ 1 (fun y => f y * cut n y) :=
    (h.smooth.mul (smooth_cut n)).of_le (by simp)
  have hk : HasCompactSupport (fun y => f y * cut n y) := (cut_compact n).mul_left
  have hi := lintegral_pow_le_pow_lintegral_fderiv volume hc hk hp'
  refine le_trans ?_ (hi.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
    (h.truncated hB hb n) hp.symm.nonneg) _))
  apply lintegral_mono
  intro x
  have hn := mul_nonneg (h.nonneg x) (show 0 ≤ cut n x from bump.nonneg)
  dsimp only
  rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hn,
    ENNReal.ofReal_rpow_of_nonneg hn hp.symm.nonneg]

end
end Landau.Velocity
