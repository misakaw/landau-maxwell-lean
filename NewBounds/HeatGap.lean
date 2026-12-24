module

public import NewBounds.Differential

@[expose] public section


namespace Landau.Velocity.Gap
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Landau.Dynamics Landau.High Landau.Velocity.Improved
variable {a b r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}



theorem affine (M N : Fin d → ℝ) {z : ℝ} (hz : 0 < z)
    (h : ∀ i, 1 - M i = z*(1 - N i)) : hotMass M = z*hotMass N := by
  have he : hotSet M = hotSet N := by
    ext i
    simp only [hotSet,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [← sub_pos,h, mul_pos_iff_of_pos_left hz, sub_pos]
  rw [hotMass,hotMass,he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem standard_bound (h : Standard μ) (hd : 2 ≤ d) :
    hotMass (diffusivity μ) ≤ 1 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < order d := by unfold order; linarith
  rcases (hotMass_nonneg (diffusivity μ)).eq_or_lt with he|he
  · rw [← he]
    norm_num
  have hs : (∑ i, diffusivity μ i) = (d:ℝ) := by
    simp only [diffusivity,← Finset.sum_div,Finset.sum_sub_distrib,h.trace,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [div_eq_iff hp.ne',order]
    ring
  have hc := cold_card_le_of_hot_nonempty _ (hot_nonempty_of_hotMass_pos _ he)
  have hc' : ((coldSet (diffusivity μ)).card:ℝ) ≤ order d := by
    have ha : (coldSet (diffusivity μ)).card+1 ≤ d := by omega
    unfold order
    have : ((coldSet (diffusivity μ)).card:ℝ)+1 ≤ d := by exact_mod_cast ha
    linarith
  rw [← cold_deviation_sum_eq_hotMass _ hs]
  calc
    _ ≤ ∑ _i ∈ coldSet (diffusivity μ), 1/order d := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [diffusivity,sub_le_iff_le_add,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
      rw [order]
      linarith only [h.diag_nonneg i]
    _ ≤ 1 := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]
      exact hc'

theorem scaled_hot (ν : Curve d) (hrs : Rescaling r s) (t : ℝ) :
    hotMass (flowCoeff ν r s t) = r^2*hotMass (diffusivity (ν t)) := by
  apply affine _ _ (pow_pos hrs.1 2)
  intro i
  rw [flowCoeff,smoothedCoeff]
  linarith only [hrs.2.2]

theorem hot_decreases (h : MomentFlow ν) (ht : 0 ≤ t) (hb : t ≤ b) :
    hotMass (diffusivity (ν b)) ≤ hotMass (diffusivity (ν t)) := by
  have hform (x : ℝ) (hx : 0 ≤ x) :
      hotMass (diffusivity (ν x)) = thermalFactor d x * hotMass (diffusivity (ν 0)) := by
    apply affine _ _ (thermalFactor_pos d x)
    intro i
    rw [h.prescribed_eq hx,prescribed]
    ring
  rw [hform b (ht.trans hb),hform t ht]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr
      (relaxationRate_pos h.dim).le))) (hotMass_nonneg _)


theorem positive_time_hot (h : MomentFlow ν) (hb : 0 < b) :
    hotMass (diffusivity (ν b)) < 1 := by
  have he : hotMass (diffusivity (ν b)) =
      thermalFactor d b * hotMass (diffusivity (ν 0)) := by
    apply affine _ _ (thermalFactor_pos d b)
    intro i
    rw [h.prescribed_eq hb.le,prescribed]
    ring
  rw [he]
  have hl : thermalFactor d b < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (relaxationRate_pos h.dim)) hb)
  exact (mul_le_of_le_one_right (thermalFactor_pos d b).le
    (standard_bound (h.normal 0 le_rfl) h.dim)).trans_lt hl

theorem smooth_hot_lt (h : MomentFlow ν) (hrs : Rescaling r s) (ht : 0 ≤ t) :
    hotMass (flowCoeff ν r s t) < 1 := by
  rw [scaled_hot ν hrs t]
  exact (mul_le_of_le_one_right (sq_nonneg r)
    (standard_bound (h.normal t ht) h.dim)).trans_lt (by linarith [hrs.2.1,hrs.2.2])

theorem smooth_decreases (h : MomentFlow ν) (hrs : Rescaling r s) (ht : 0 ≤ t)
    (htb : t ≤ b) :
    imbalance (flowCoeff ν r s b)^2 ≤ imbalance (flowCoeff ν r s t)^2 := by
  have hle : hotMass (flowCoeff ν r s b) ≤ hotMass (flowCoeff ν r s t) := by
    rw [scaled_hot ν hrs b,scaled_hot ν hrs t]
    exact mul_le_mul_of_nonneg_left (hot_decreases h ht htb) (sq_nonneg _)
  have hb := sub_pos.mpr (smooth_hot_lt h hrs (ht.trans htb))
  have h₁ := sub_pos.mpr (smooth_hot_lt h hrs ht)
  unfold imbalance
  apply pow_le_pow_left₀ (div_nonneg (hotMass_nonneg _) hb.le)
  rw [div_le_div_iff₀ hb h₁]
  linarith only [hle]

theorem smooth_limit (h : MomentFlow ν) (hb : 0 < b) :
    Tendsto (fun n => imbalance (flowCoeff ν (regR n) (regS n) b))
      atTop (𝓝 (imbalance (diffusivity (ν b)))) := by
  have ht : Tendsto (fun n => hotMass (flowCoeff ν (regR n) (regS n) b)) atTop
      (𝓝 (hotMass (diffusivity (ν b)))) := by
    simp only [scaled_hot ν (rescaling_reg _) b]
    simpa using (tendsto_regR.pow 2).mul_const (hotMass (diffusivity (ν b)))
  exact ht.div (tendsto_const_nhds.sub ht) (sub_pos.mpr (positive_time_hot h hb)).ne'

end
end Landau.Velocity.Gap
