module
public import Sharp.EarlyScalar
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {t a b : ℝ}





theorem early_slice (hv : MomentFlow ν) (ht : 0 ≤ t) {r s c : ℝ}
    (hs : Rescaling r s) (hc : 0 ≤ c) (hc' : c < 1)
    (he : 8*(d:ℝ)*(Real.exp (2*t)-1) ≤ 1-c)
    (hm : ∀ i, 1-c ≤ diffusivity (ν 0) i)
    [IsProbabilityMeasure (law (flowLog ν r s t))]
    (h : Regular (flowLog ν r s t)) :
    2*(Real.exp (2*t)-1) * along (flowCoeff ν r s) (flowLog ν r s) t +
      (Real.exp (2*t)-1)^2 * (along (flowCoeff ν r s) (flowLog ν r s) t +
        rate (flowCoeff ν r s) (flowLog ν r s) t / 2) ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq₀ := order_pos hd
  have hl : 1/order d ≤ 1 := (div_le_iff₀ hq₀).mpr (by unfold order; linarith)
  have h₁ (i : Fin d) : diffusivity (ν 0) i ≤ 1+1/order d := by
    rw [diffusivity,div_le_iff₀ hq₀,add_mul,div_mul_cancel₀ _ hq₀.ne',order]
    linarith only [(hv.normal 0 le_rfl).diag_nonneg i]
  have hbnd := coeff_band hv ht hc (one_div_nonneg.mpr hq₀.le) hm h₁ hs
  have hb : 3*(d:ℝ)*c + (c+1/order d)/2 ≤ order d*7 := by
    have hq' : order d = (d:ℝ)-1 := rfl
    linarith only [mul_le_mul_of_nonneg_left hc'.le (Nat.cast_nonneg (α := ℝ) d),
      hc',hl,hq',hd']
  apply early_scalar hd ht hc hc' he
  exact band_rate hd h _ ht hc hc' (by positivity) (by norm_num)
    hb (fun i => (hbnd i).1) (fun i => (hbnd i).2)

/-- The physical estimate holds before the explicit time set by the
smallest initial diffusion eigenvalue. It is uniform in the starting law. -/
theorem physical_early (hv : MomentFlow ν) (ht : 0 < t)
    (hm : ∀ i, 8*(d:ℝ)*(Real.exp (2*t)-1) ≤ diffusivity (ν 0) i) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have hd₀ : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let w := 8*(d:ℝ)*(Real.exp (2*t)-1)
  have hw₀ : 0 < w := mul_pos (by positivity)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  have hw₁ : w ≤ 1 := by
    have hsum : (∑ _i : Fin d, w) ≤ ∑ i, diffusivity (ν 0) i :=
      Finset.sum_le_sum (fun i _ => hm i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      (hv.normal 0 le_rfl).sum_diffusivity hd] at hsum
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hd₀
  have h₀ : ∀ i, 1-(1-w) ≤ diffusivity (ν 0) i := by simpa [w] using hm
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
    filter_upwards [hf.regular_ae ht.le,ae_restrict_mem measurableSet_Icc] with x hreg hx
    have := hf.probability x hx
    have hx' : 8*(d:ℝ)*(Real.exp (2*x)-1) ≤ 1-(1-w) := by
      rw [sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right
        (Real.exp_le_exp.mpr (by linarith [hx.2])) _) (by positivity)
    exact early_slice hv hx.1 (rescaling_reg n) (sub_nonneg.mpr hw₁)
      (sub_lt_self _ hw₀) hx' h₀ hreg
  have hzero : scaledGap C (along M U) 0 = 0 := by simp [scaledGap,scale]
  rw [hzero,scaledGap] at hw
  have hle := nonpos_of_mul_nonpos_right hw (scale_range ht).1
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  rw [decayCap,le_div_iff₀ he,mul_comm]
  exact sub_nonpos.mp hle


#print axioms early_slice
#print axioms physical_early
end
end Landau.Sharp
