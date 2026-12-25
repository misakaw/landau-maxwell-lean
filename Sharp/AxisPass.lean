module
public import Sharp.UniformBudget
public import Sharp.ShortBudget
public import Sharp.PhysicalLate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ : ℝ}

def MinDiffusion (μ : Measure (Space d)) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ ∀ i, δ ≤ diffusivity μ i

def AxisDominance (ν : Curve d) (δ : ℝ) : Prop :=
  ∀ t, 0 < t → ∀ n i, scale t * (scale t+δ*Real.exp (-2*t)) *
    info (flowLog ν (regR n) (regS n) t) i ≤ 1

theorem early_from_axes (hv : MomentFlow ν) (ht : 0 < t)
    (hs : onset d t ≤ δ) (h : AxisDominance ν δ) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have hδ := (onset_pos hd ht).trans_le hs
  refine cap_of_smoothed hv ht (by positivity) fun n => ?_
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  let C := (d:ℝ)+1
  have hf := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
    (hf.rate_integrable ht.le)
  have hw : scaledGap C (along M U) t ≤ scaledGap C (along M U) 0 := by
    apply integrated_scaled ht.le (along M U) (rate M U) hi (fun x hx => hf.balance hx)
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [hf.regular_ae ht.le,(volume.restrict (Icc 0 t)).ae_ne 0,ae_restrict_mem measurableSet_Icc] with x hreg hne hx
    have := hf.probability x hx
    have hx₀ := lt_of_le_of_ne hx.1 (Ne.symm hne)
    have hp := source_from_axes hv hx₀ n hreg hδ.le (h x hx₀ n)
    exact hp.trans (add_le_add_right (short_budget hd hx₀
      ((onset_mono hd hx.2).trans hs)) _)
  have hzero : scaledGap C (along M U) 0 = 0 := by simp [scaledGap,scale]
  rw [hzero,scaledGap] at hw
  have hle := nonpos_of_mul_nonpos_right hw (scale_range ht).1
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  rw [decayCap,le_div_iff₀ he,mul_comm]
  exact sub_nonpos.mp hle


theorem uniform_late_of_axes (hv : MomentFlow ν)
    (hδ : 0 ≤ δ) (hdom : AxisDominance ν δ) (ha : uniformTime ≤ a) (hab : a ≤ b) :
    scale b * (ScaledD ν b - ((d:ℝ)+1)) ≤ scale a * (ScaledD ν a - ((d:ℝ)+1)) := by
  have ha₀ := uniformTime_pos.trans_le ha
  refine le_of_tendsto_of_tendsto' (scaled_limit hv (ha₀.trans_le hab) _)
    (scaled_limit hv ha₀ _) fun n => ?_
  have h := hv.smoothed (b := b) (rescaling_reg n) ha₀.le
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h.rate_integrable hab)
  apply integrated_scaled hab _ _ hi (fun x hx => h.balance hx)
  apply (ae_restrict_iff' measurableSet_Icc).mp
  filter_upwards [h.regular_ae hab,ae_restrict_mem measurableSet_Icc] with x hreg hx
  have := h.probability x hx
  have hx₀ := ha₀.trans_le hx.1
  have hp := source_from_axes hv hx₀ n hreg hδ (hdom x hx₀ n)
  exact hp.trans (add_le_add_right (uniform_budget hv.dim (ha.trans hx.1) hδ) _)

theorem uniform_continue_of_axes (hv : MomentFlow ν)
    (hδ : 0 ≤ δ) (hdom : AxisDominance ν δ) (ha : uniformTime ≤ a) (hab : a ≤ b)
    (h : ScaledD ν a ≤ (d:ℝ)+1) : ScaledD ν b ≤ (d:ℝ)+1 := by
  have ha₀ := uniformTime_pos.trans_le ha
  have hn := (uniform_late_of_axes hv hδ hdom ha hab).trans (mul_nonpos_of_nonneg_of_nonpos
    (scale_range ha₀).1.le (sub_nonpos.mpr h))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hn (scale_range (ha₀.trans_le hab)).1)


#print axioms uniform_continue_of_axes
#print axioms early_from_axes

end
end Landau.Sharp
