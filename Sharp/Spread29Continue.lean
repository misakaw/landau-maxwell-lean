module
public import Sharp.Excursion
public import Sharp.SliceContinue
public import Sharp.ChordModes

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem nonpositive_of_deriv_on_pos {a b : ℝ} (hab : a ≤ b)
    (Z : ℝ → ℝ) (hZac : AbsolutelyContinuousOnInterval Z a b)
    (hstart : Z a ≤ 0)
    (hderiv : ∀ᵐ x : ℝ, x ∈ Icc a b → 0 < Z x → deriv Z x ≤ 0) :
    Z b ≤ 0 := by
  let P : ℝ → ℝ := fun x => max 0 (Z x)
  have hLip : LipschitzWith 1 (fun x : ℝ => |x|) := by
    apply LipschitzWith.mk_one
    intro x z
    rw [Real.dist_eq]
    exact abs_abs_sub_abs_le x z
  have habs : AbsolutelyContinuousOnInterval (fun x => |Z x|) a b :=
    hLip.comp_absolutelyContinuousOnInterval hZac
  have hsum : AbsolutelyContinuousOnInterval (fun x => Z x + |Z x|) a b :=
    hZac.add habs
  have hPac : AbsolutelyContinuousOnInterval P a b := by
    have hhalf := hsum.const_mul (1/2)
    apply hhalf.congr
    intro x hx
    change (1/2) * (Z x + |Z x|) = P x
    dsimp [P]
    rcases le_total 0 (Z x) with h | h
    · rw [max_eq_right h, abs_of_nonneg h]
      ring
    · rw [max_eq_left h, abs_of_nonpos h]
      ring
  have hPstart : P a = 0 := by dsimp [P]; rw [max_eq_left hstart]
  have hPderiv : ∀ᵐ x : ℝ, x ∈ Icc a b → deriv P x ≤ 0 := by
    filter_upwards [hPac.ae_differentiableAt, hZac.ae_differentiableAt,
      hderiv, (volume.ae_ne a), (volume.ae_ne b)]
      with x hPd hZd hs hxa hxb
    intro hx
    have hxIoo : x ∈ Ioo a b := by
      exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
    have hnhds : uIcc a b ∈ 𝓝 x := by
      rw [uIcc_of_le hab]
      exact Icc_mem_nhds hxIoo.1 hxIoo.2
    have hP' := (hPd (by simpa [uIcc_of_le hab] using hx)).hasDerivAt
    by_cases hp : 0 < Z x
    · have hcont := hZac.continuousOn.continuousAt hnhds
      have hnear : ∀ᶠ z in 𝓝 x, 0 < Z z :=
        hcont.eventually (isOpen_Ioi.mem_nhds hp)
      have heq : P =ᶠ[𝓝 x] Z := by
        filter_upwards [hnear] with z hz
        simp [P, max_eq_right hz.le]
      have hZ' := (hZd (by simpa [uIcc_of_le hab] using hx)).hasDerivAt
      have hEq := hZ'.congr_of_eventuallyEq heq
      have hder : deriv P x = deriv Z x := hEq.deriv
      rw [hder]
      exact hs hx hp
    · have hn : Z x ≤ 0 := le_of_not_gt hp
      have hmin : IsLocalMin P x := by
        refine Filter.Eventually.of_forall ?_
        intro z
        change max 0 (Z x) ≤ max 0 (Z z)
        rw [max_eq_left hn]
        exact le_max_left _ _
      have hz := hmin.hasDerivAt_eq_zero hP'
      rw [hz]
  have hnonneg : 0 ≤ ∫ x in a..b, -deriv P x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hPderiv] with x hx hxI
    exact neg_nonneg.mpr (hx hxI)
  rw [intervalIntegral.integral_neg, hPac.integral_deriv_eq_sub] at hnonneg
  have hPb : P b ≤ 0 := by rw [← hPstart]; linarith
  exact (le_max_right 0 (Z b)).trans hPb

/-- Positive-excursion propagation with an accumulated source. The
instantaneous source may change sign; only `H ≥ 0` is needed. -/
theorem positive_scaled_source {a b C : ℝ} (hab : a ≤ b) (y g h H : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hbal : ∀ x ∈ Icc a b, y x - y a = ∫ t in a..x, g t)
    (hHac : AbsolutelyContinuousOnInterval H a b)
    (hHderiv : ∀ᵐ x : ℝ, x ∈ Icc a b →
      deriv H x = 2 * Real.exp (-2*x) * h x)
    (hstart : scaledGap C y a ≤ H a)
    (hstat : ∀ᵐ x : ℝ, x ∈ Icc a b → H x < scaledGap C y x →
      2*(Real.exp (2*x)-1)*y x +
        (Real.exp (2*x)-1)^2 * (y x + g x/2) ≤ C + h x) :
    scaledGap C y b ≤ H b := by
  obtain ⟨hy, hderiv⟩ := balance_derivative hab y g hg hbal
  have hgapac := scaledGap_ac (C := C) hy
  let Z : ℝ → ℝ := fun x => scaledGap C y x - H x
  have hZac : AbsolutelyContinuousOnInterval Z a b := hgapac.sub hHac
  have hstartZ : Z a ≤ 0 := by dsimp [Z]; linarith
  have hderivZ : ∀ᵐ x : ℝ, x ∈ Icc a b → 0 < Z x → deriv Z x ≤ 0 := by
    filter_upwards [hZac.ae_differentiableAt, hgapac.ae_differentiableAt,
      hHac.ae_differentiableAt, hy.ae_differentiableAt, hderiv,
      hHderiv, hstat, (volume.ae_ne a), (volume.ae_ne b)]
      with x hZd hGd hHd hyx hgy hh hs hxa hxb
    intro hx hpos
    have hxIoo : x ∈ Ioo a b := by
      exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
    have hnhds : uIcc a b ∈ 𝓝 x := by
      rw [uIcc_of_le hab]
      exact Icc_mem_nhds hxIoo.1 hxIoo.2
    have hy' : HasDerivAt y (g x) x := by
      have hdy := (hyx (by simpa [uIcc_of_le hab] using hx)).hasDerivAt
      convert hdy using 1
      exact (hgy hx).symm
    have hGap' := scaledGap_derivative (C := C) hy'
    have hH' : HasDerivAt H (deriv H x) x :=
      (hHd (by simpa [uIcc_of_le hab] using hx)).hasDerivAt
    have hZ' := hGap'.sub hH'
    have hZder : deriv Z x =
        2 * Real.exp (-2*x) *
          (2*(Real.exp (2*x)-1)*y x-C+
            (Real.exp (2*x)-1)^2*(y x+g x/2)) - deriv H x := by
      have heq : HasDerivAt Z
          (2 * Real.exp (-2*x) *
            (2*(Real.exp (2*x)-1)*y x-C+
              (Real.exp (2*x)-1)^2*(y x+g x/2)) - deriv H x) x := by
        change HasDerivAt (scaledGap C y - H) _ x
        exact hZ'
      exact heq.deriv
    have hsrc := hs hx (by simpa [Z] using hpos)
    have hsrc := hs hx (by simpa [Z] using hpos)
    have hinner : 2*(Real.exp (2*x)-1)*y x-C+
        (Real.exp (2*x)-1)^2*(y x+g x/2) ≤ h x := by linarith
    rw [hZder, hh hx]
    have hf : 0 ≤ 2*Real.exp (-2*x) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hinner hf
    linarith
  have hz := nonpositive_of_deriv_on_pos hab Z hZac hstartZ hderivZ
  dsimp [Z] at hz
  linarith

/-- One regular approximation: the cost estimate above `d+k` propagates
with the source primitive `H`. -/
theorem spread29_regular {a b d k C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hd : 0 < d) (hk : 0 ≤ k) (y g h H : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hbal : ∀ x ∈ Icc a b, y x - y a = ∫ t in a..x, g t)
    (hHac : AbsolutelyContinuousOnInterval H a b)
    (hHderiv : ∀ᵐ x : ℝ, x ∈ Icc a b →
      deriv H x = 2 * Real.exp (-2*x) * h x)
    (hHnonneg : ∀ x ∈ Icc a b, 0 ≤ H x) (hHstart : H a = 0)
    (hC : d+k ≤ C) (hstart : (Real.exp (2*a)-1)*y a ≤ C)
    (hcost : ∀ᵐ x : ℝ, x ∈ Icc a b →
      d+k ≤ (Real.exp (2*x)-1)*y x →
        2*(Real.exp (2*x)-1)*y x +
          (Real.exp (2*x)-1)^2*(y x+g x/2) +
          (((Real.exp (2*x)-1)*y x-d)^2)/d-d ≤ k+k^2/d+h x) :
    (Real.exp (2*b)-1)*y b ≤ C+H b/scale b := by
  have hstat : ∀ᵐ x : ℝ, x ∈ Icc a b →
      H x < scaledGap C y x →
        2*(Real.exp (2*x)-1)*y x +
          (Real.exp (2*x)-1)^2*(y x+g x/2) ≤ C+h x := by
    filter_upwards [hcost] with x hc
    intro hx hexcost
    have hscale : 0 < Real.exp (2*x)-1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [ha, hx.1]))
    have hvalue : d+k ≤ (Real.exp (2*x)-1)*y x := by
      have hexc : H x < scaledGap C y x := hexcost
      have hp : 0 < scaledGap C y x :=
        lt_of_le_of_lt (hHnonneg x hx) hexc
      dsimp [scaledGap] at hp
      have hsc : 0 < scale x := (scale_range (ha.trans_le hx.1)).1
      have hv : 0 < (Real.exp (2*x)-1)*y x-C :=
        (mul_pos_iff_of_pos_left hsc).mp hp
      have hval : d+k ≤ (Real.exp (2*x)-1)*y x := by linarith [hC]
      exact hval
    have hc' := hc hx hvalue
    have hdiff : k ≤ (Real.exp (2*x)-1)*y x-d := by linarith
    have hsq : k^2/d ≤ (((Real.exp (2*x)-1)*y x-d)^2)/d := by
      apply div_le_div_of_nonneg_right
      · nlinarith [hk, hdiff]
      · exact le_of_lt hd
    have hbase : 2*(Real.exp (2*x)-1)*y x +
        (Real.exp (2*x)-1)^2*(y x+g x/2) ≤ d+k+h x := by linarith
    linarith
  have hstart' : scaledGap C y a ≤ H a := by
    dsimp [scaledGap]
    rw [hHstart]
    exact mul_nonpos_of_nonneg_of_nonpos (scale_range ha).1.le (by linarith [hstart])
  have hout := positive_scaled_source hab y g h H hg hbal hHac hHderiv
    hstart' hstat
  dsimp [scaledGap] at hout
  have hbpos : 0 < Real.exp (2*b)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [ha, hab]))
  have hs : 0 < scale b := scale_range (ha.trans_le hab) |>.1
  have hout' : (Real.exp (2*b)-1)*y b-C ≤ H b/scale b := by
    apply (le_div_iff₀ hs).2
    simpa [scaledGap, mul_comm] using hout
  linarith

/-- Weak-flow propagation. The cost assumption is imposed only on regular
positive-time slices above the threshold. -/
theorem spread29_flow {d : ℕ} {ν : Curve d} (hv : MomentFlow ν)
    (hdim : 2 ≤ d) {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 ≤ k)
    (hstartBound : ScaledD ν a ≤ (d:ℝ)+k)
    (H : ℝ → ℝ) (hfun : ℝ → ℝ)
    (hHac : AbsolutelyContinuousOnInterval H a b)
    (hHderiv : ∀ᵐ x : ℝ, x ∈ Icc a b →
      deriv H x = 2*Real.exp (-2*x)*hfun x)
    (hHnonneg : ∀ x ∈ Icc a b, 0 ≤ H x) (hHstart : H a = 0)
    (hHbudget : H b/scale b ≤ 1-k)
    (hcost : ∀ x ∈ Icc a b, ∀ n,
      Regular (flowLog ν (regR n) (regS n) x) →
      d+k ≤ sliceValue ν n x →
        sliceCost ν n x ≤ k+k^2/(d:ℝ)+hfun x) :
    ScaledD ν b ≤ (d:ℝ)+1 := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  by_contra hnot
  have hgap : 0 < ScaledD ν b-((d:ℝ)+1) := sub_pos.mpr (lt_of_not_ge hnot)
  let ε : ℝ := (ScaledD ν b-((d:ℝ)+1))/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let C : ℝ := (d:ℝ)+k+ε
  have hstartLim : scale a*(ScaledD ν a-C) < 0 := by
    have hs := (scale_range ha).1
    have hneg : ScaledD ν a-C < 0 := by
      dsimp [C]
      linarith [hstartBound, hε]
    exact mul_neg_of_pos_of_neg hs hneg
  have hstartEventually : ∀ᶠ n : ℕ in atTop,
      scaledGap C (along (flowCoeff ν (regR n) (regS n))
        (flowLog ν (regR n) (regS n))) a ≤ 0 := by
    filter_upwards [(scaled_limit hv ha C).eventually (Iio_mem_nhds hstartLim)]
      with n hn
    exact hn.le
  have hterminalEventually : ∀ᶠ n : ℕ in atTop,
      scale b*(sliceValue ν n b-C) ≤ H b := by
    filter_upwards [hstartEventually] with n hn
    let M := flowCoeff ν (regR n) (regS n)
    let U := flowLog ν (regR n) (regS n)
    have hf := hv.smoothed (b := b) (rescaling_reg n) ha.le
    have hrate : IntervalIntegrable (rate M U) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf.rate_integrable hab)
    have hbal : ∀ x ∈ Icc a b, along M U x-along M U a =
        ∫ t in a..x, rate M U t := by
      intro x hx
      exact hf.balance hx
    have hcostAE : ∀ᵐ x : ℝ, x ∈ Icc a b →
        d+k ≤ sliceValue ν n x → sliceCost ν n x ≤ k+k^2/(d:ℝ)+hfun x := by
      have hregAE : ∀ᵐ x : ℝ, x ∈ Icc a b →
          Regular (flowLog ν (regR n) (regS n) x) :=
        (ae_restrict_iff' measurableSet_Icc).1 (hf.regular_ae hab)
      filter_upwards [hregAE] with x hreg
      intro hx hvx
      exact hcost x hx n (hreg hx) hvx
    have hstartn : (Real.exp (2*a)-1)*along M U a ≤ (d:ℝ)+k+ε := by
      have hscale : 0 < scale a := (scale_range ha).1
      have hn' : scale a*((Real.exp (2*a)-1)*along M U a-C) ≤ 0 := by
        simpa [scaledGap, sliceValue, C, M, U] using hn
      have hdiff : (Real.exp (2*a)-1)*along M U a-C ≤ 0 := by
        by_contra hbad
        have hpos : 0 < (Real.exp (2*a)-1)*along M U a-C := lt_of_not_ge hbad
        exact (not_lt_of_ge hn') (mul_pos hscale hpos)
      dsimp [C] at hdiff
      change (Real.exp (2*a)-1)*along M U a ≤ (d:ℝ)+k+ε
      linarith
    have hout := spread29_regular (C := C) ha hab hd hk (along M U) (rate M U)
      hfun H hrate hbal hHac hHderiv hHnonneg hHstart (by dsimp [C]; linarith [hk])
      hstartn hcostAE
    have hscale : 0 < scale b := (scale_range (ha.trans_le hab)).1
    have hconv : scale b*((Real.exp (2*b)-1)*along M U b-C) ≤ H b := by
      have hout' : (Real.exp (2*b)-1)*along M U b-C ≤ H b/scale b := by
        linarith
      have hmul := (le_div_iff₀ hscale).mp hout'
      simpa [mul_comm] using hmul
    simpa [sliceValue, M, U, C, scaledGap] using hconv
  have hbound : scale b*(ScaledD ν b-C) ≤ H b := by
    have hlim := le_of_tendsto (scaled_limit hv (ha.trans_le hab) C) hterminalEventually
    simpa [scaledGap, sliceValue] using hlim
  have hs : 0 < scale b := (scale_range (ha.trans_le hab)).1
  have hfinal : ScaledD ν b ≤ (d:ℝ)+k+ε+H b/scale b := by
    have ht := (le_div_iff₀ hs).2 (by simpa [mul_comm] using hbound)
    dsimp [C] at ht
    linarith
  have hbudget : (d:ℝ)+k+ε+H b/scale b ≤ (d:ℝ)+1+ε := by
    have := hHbudget
    linarith
  have hupper : ScaledD ν b ≤ (d:ℝ)+1+ε := hfinal.trans hbudget
  dsimp [ε] at hupper
  linarith

end
end Landau.Sharp
