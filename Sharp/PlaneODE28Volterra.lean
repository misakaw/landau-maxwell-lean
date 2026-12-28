module
public import Sharp.PlaneODE28J

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PlaneAxis

theorem rankJ_linear_combo (t x : ℝ) (ht : t ≠ 0) :
    -2*rankJ_A t x+8*x*rankJ_B t x =
      7+x-1/(2*t)+6*t*(x-1)*(5*x+3) := by
  unfold rankJ_A rankJ_B
  field_simp [ht]
  ring

theorem rank_one_clockAxisJ_difference_kernel {μ : Measure (Space 2)} {t x : ℝ}
    (ht : 0 < t) (hx : 0 < x)
    (hh : diffusivity μ 0 = 0) (hc : diffusivity μ 1 = 2) :
    clockAxisJ μ 0 t x-clockAxisJ μ 1 t x =
      2*Real.exp (6*t*(x-1))*
        (Real.exp (-8*t*x)*
          (7+x-1/(2*t)+6*t*(x-1)*(5*x+3)) +
          32/t*Real.exp (-8*t*x)*thermalKernel (t*x)) := by
  rw [rank_one_clockAxisJ_difference ht hx hh hc, rankJ_linear_combo t x ht.ne']
  have hs : t*x ≠ 0 := ne_of_gt (mul_pos ht hx)
  rw [thermalKernel_eq (t*x) hs]
  have hepos : 1 < Real.exp (16*t*x) := by
    have hpos : 0 < 16*t*x := by positivity
    have h := Real.exp_lt_exp.mpr hpos
    simpa using h
  have he : Real.exp (16*t*x)-1 ≠ 0 := ne_of_gt (sub_pos.mpr hepos)
  have hdenId : 1-Real.exp (-16*t*x) =
      Real.exp (-16*t*x)*(Real.exp (16*t*x)-1) := by
    have heprod : Real.exp (-16*t*x)*Real.exp (16*t*x)=1 := by
      rw [← Real.exp_add,show -16*t*x+16*t*x=0 by ring,Real.exp_zero]
    calc
      1-Real.exp (-16*t*x) = Real.exp (-16*t*x)*Real.exp (16*t*x)-Real.exp (-16*t*x) := by rw [heprod]
      _ = _ := by ring
  have heexp : Real.exp (-24*t*x) = Real.exp (-8*t*x)*Real.exp (-16*t*x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hden : 1-Real.exp (-16*t*x) ≠ 0 := by
    rw [hdenId]
    positivity
  have hsecond : 32*t*x^2*Real.exp (-24*t*x)/(1-Real.exp (-16*t*x)) =
      32/t*Real.exp (-8*t*x)*(t*x)^2/(Real.exp (16*t*x)-1) := by
    rw [heexp,hdenId]
    field_simp [ht.ne',he,Real.exp_ne_zero]
  rw [hsecond]
  ring

theorem rank_one_clockAxisJ_difference_kernel_zero {μ : Measure (Space 2)} {t : ℝ}
    (ht : 0 < t) (hh : diffusivity μ 0 = 0) (hc : diffusivity μ 1 = 2) :
    clockAxisJ μ 0 t 0-clockAxisJ μ 1 t 0 =
      2*Real.exp (6*t*(0-1))*
        (Real.exp (-8*t*0)*
          (7+0-1/(2*t)+6*t*(0-1)*(5*0+3)) +
          32/t*Real.exp (-8*t*0)*thermalKernel (t*0)) := by
  have hrate : relaxationRate 2 = 8 := by norm_num [relaxationRate,order]
  have hpt0 : prescribed μ (t*0) 0 = 0 := by
    simp [prescribed,thermalFactor,hrate,hh]
  have hpt1 : prescribed μ (t*0) 1 = 2 := by
    simp [prescribed,thermalFactor,hrate,hc]
  have hroot0 : clockRootD μ 0 t 0 = 0 := by
    simp [clockRootD,clockRoot,driftRate,order]
  have hroot1 : clockRootD μ 1 t 0 = 0 := by
    simp [clockRootD,clockRoot,driftRate,order]
  have htroot : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have hk0 : thermalKernel (t*0) = 0 := by
    simp [thermalKernel,sinhSlope,dslope_same,Real.deriv_sinh]
  rw [clockAxisJ,hroot0,hpt0,clockAxisJ,hroot1,hpt1,hk0]
  norm_num [clockAxisG,order]
  have htwo : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow,htwo]
  have htsq : (Real.sqrt t)^2=t := Real.sq_sqrt ht.le
  have htfour : (Real.sqrt t)^4=t^2 := by
    calc
      (Real.sqrt t)^4 = ((Real.sqrt t)^2)^2 := by ring
      _ = t^2 := by rw [htsq]
  field_simp [htroot]
  nlinarith [htsq,htfour]

def rankJPoly (t s : ℝ) :=
  Real.exp (-2*s)*(s+30*s^2-(1/2)+t*(7-12*s-18*t))

def rankJVolterra (t : ℝ) := ∫ s in (0:ℝ)..t, rankJPoly t s

def rankJClosed (t : ℝ) :=
  (15/2)+(t/2)-9*t^2+Real.exp (-2*t)*(-(15/2)-16*t)

theorem rankJVolterra_eq_closed (t : ℝ) : rankJVolterra t = rankJClosed t := by
  have hderiv (s : ℝ) : HasDerivAt
      (fun z : ℝ => Real.exp (-2*z)*
        (-15*z^2+(6*t-(31/2))*z-(15/2)-(t/2)+9*t^2))
      (rankJPoly t s) s := by
    have hid : HasDerivAt (fun z : ℝ => z) 1 s := hasDerivAt_id' s
    have hsquare : HasDerivAt (fun z : ℝ => z^2) (2*s) s := by
      convert hid.pow 2 using 1
      norm_num
    have hq : HasDerivAt
        (fun z : ℝ => -15*z^2+(6*t-(31/2))*z-(15/2)-(t/2)+9*t^2)
        (-30*s+(6*t-(31/2))) s := by
      convert ((hsquare.const_mul (-15)).add
        ((hid.const_mul (6*t-(31/2))).add_const (-(15/2)-(t/2)+9*t^2))) using 1
      · funext z
        simp
        ring
      · ring
    have he : HasDerivAt (fun z : ℝ => Real.exp (-2*z)) (-2*Real.exp (-2*s)) s := by
      convert ((hid.const_mul (-2)).exp) using 1
      ring
    convert he.mul hq using 1
    unfold rankJPoly
    ring_nf
  have hcont : Continuous (fun s : ℝ => rankJPoly t s) := by
    unfold rankJPoly
    fun_prop
  rw [rankJVolterra]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) (hcont.intervalIntegrable 0 t)]
  simp only [rankJClosed]
  norm_num
  field_simp
  ring_nf

theorem rank_one_clockAxisJ_integral_scaled {μ : Measure (Space 2)} {t : ℝ}
    (ht : 0 < t) (hh : diffusivity μ 0 = 0) (hc : diffusivity μ 1 = 2) :
    (∫ x in (0:ℝ)..1,
      t^2*((clockAxisJ μ 0 t x-clockAxisJ μ 1 t x)/2)) =
        Real.exp (-6*t)*rankJVolterra t+32*Real.exp (-6*t)*integralMinus t := by
  have hpoint (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      t^2*((clockAxisJ μ 0 t x-clockAxisJ μ 1 t x)/2) =
        Real.exp (-6*t)*(t*rankJPoly t (t*x))+
          32*Real.exp (-6*t)*(t*kernelMinus (t*x)) := by
    have hJ : clockAxisJ μ 0 t x-clockAxisJ μ 1 t x =
        2*Real.exp (6*t*(x-1))*
          (Real.exp (-8*t*x)*(7+x-1/(2*t)+6*t*(x-1)*(5*x+3))+
            32/t*Real.exp (-8*t*x)*thermalKernel (t*x)) := by
      rcases hx.1.eq_or_lt with hx0 | hxpos
      · subst x
        exact rank_one_clockAxisJ_difference_kernel_zero ht hh hc
      · exact rank_one_clockAxisJ_difference_kernel ht hxpos hh hc
    rw [hJ]
    rw [show Real.exp (6*t*(x-1))=Real.exp (-6*t)*Real.exp (6*t*x) by
      rw [← Real.exp_add]; congr 1; ring]
    rw [kernelMinus]
    have hpolyN :
        t*2*(7+x)-1+t^2*6*2*(x-1)*(x*5+3) =
          t*x*2*(1+t*x*30)-1+t*2*(7-t*x*12-t*18) := by
      field_simp [ht.ne']
      ring
    field_simp [ht.ne']
    unfold rankJPoly
    field_simp [ht.ne']
    have hinner' : Real.exp (t*6*x)*Real.exp (-8*t*x)=Real.exp (-(t*x*2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [show -(t*x*8) = -8*t*x by ring,hinner']
    rw [hpolyN]
  have hpolyInt : (∫ x in (0:ℝ)..1, t*rankJPoly t (t*x)) = rankJVolterra t := by
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun s : ℝ => rankJPoly t s) ht.ne']
    simp [rankJVolterra,smul_eq_mul]
    field_simp [ht.ne']
  have hkernelInt : (∫ x in (0:ℝ)..1, t*kernelMinus (t*x)) = integralMinus t := by
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun s : ℝ => kernelMinus s) ht.ne']
    simp [integralMinus,smul_eq_mul]
    field_simp [ht.ne']
  rw [intervalIntegral.integral_congr (fun x hx => hpoint x (by
    simpa only [Set.uIcc_of_le zero_le_one] using hx))]
  have hpolyCont : Continuous (rankJPoly t) := by
    unfold rankJPoly
    fun_prop
  have hfirst : IntervalIntegrable (fun x : ℝ => Real.exp (-6*t)*(t*rankJPoly t (t*x))) volume 0 1 := by
    have hc : Continuous (fun x : ℝ => Real.exp (-6*t)*(t*rankJPoly t (t*x))) := by
      exact continuous_const.mul (continuous_const.mul (hpolyCont.comp (by fun_prop)))
    exact hc.intervalIntegrable _ _
  have hsecond : IntervalIntegrable (fun x : ℝ => 32*Real.exp (-6*t)*(t*kernelMinus (t*x))) volume 0 1 := by
    have hc : Continuous (fun x : ℝ => 32*Real.exp (-6*t)*(t*kernelMinus (t*x))) := by
      exact continuous_const.mul (continuous_const.mul
        (kernelMinus_continuous.comp (by fun_prop)))
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hfirst hsecond,
    intervalIntegral.integral_const_mul]
  rw [hpolyInt,intervalIntegral.integral_const_mul,hkernelInt]

def rankHotState (μ : Measure (Space 2)) (hs : Standard μ) (t : ℝ) :=
  t^2*clockResidual (by omega) hs t 0 (clockProjection μ t 0)

def rankColdState (μ : Measure (Space 2)) (hs : Standard μ) (t : ℝ) :=
  t^2*clockResidual (by omega) hs t 1 (clockProjection μ t 1)

theorem rankHotState_explicit {μ : Measure (Space 2)} {t : ℝ}
    (hs : Standard μ) (ht : 0 < t) (hh : diffusivity μ 0=0) (hc : diffusivity μ 1=2) :
    rankHotState μ hs t =
      (1-Real.exp (-2*t))/2+32*Real.exp (-2*t)*integralPlus t+
      Real.exp (-6*t)*rankJClosed t+32*Real.exp (-6*t)*integralMinus t+
      Real.exp (-6*t)*(9*t^2-t/2)-8*t^2*(u t)^2-
      t^2*(4*((u t)^2-R t))^2/C t := by
  rw [rankHotState]
  have hJ : (∫ x in (0:ℝ)..1,
      t^2*((clockAxisJ μ 0 t x-clockAxisJ μ 1 t x)/2)) =
      Real.exp (-6*t)*rankJClosed t+32*Real.exp (-6*t)*integralMinus t := by
    rw [rank_one_clockAxisJ_integral_scaled ht hh hc,rankJVolterra_eq_closed]
  have hJform : (∫ x in (0:ℝ)..1,
      t^2*(clockAxisJ μ 0 t x*(1/2)+clockAxisJ μ 1 t x*(-1/2))) =
      Real.exp (-6*t)*rankJClosed t+32*Real.exp (-6*t)*integralMinus t := by
    have heq : (fun x : ℝ => t^2*(clockAxisJ μ 0 t x*(1/2)+clockAxisJ μ 1 t x*(-1/2))) =
        (fun x => t^2*((clockAxisJ μ 0 t x-clockAxisJ μ 1 t x)/2)) := by
      funext x
      ring
    rw [heq]
    exact hJ
  have hJscale : t^2*(∫ x in (0:ℝ)..1,
      clockAxisJ μ 0 t x*(1/2)+clockAxisJ μ 1 t x*(-1/2)) =
      Real.exp (-6*t)*rankJClosed t+32*Real.exp (-6*t)*integralMinus t := by
    rw [← intervalIntegral.integral_const_mul]
    exact hJform
  rw [hot_residual_explicit (by omega) hs ht hh,
    clockSpeedSq_rankOne_integrals μ t (by omega) hs ht hh hc]
  simp only [mul_add,mul_sub]
  rw [hJscale]
  field_simp [ht.ne']
  ring

theorem rankColdState_explicit {μ : Measure (Space 2)} {t : ℝ}
    (hs : Standard μ) (ht : 0 < t) (hh : diffusivity μ 0=0) (hc : diffusivity μ 1=2) :
    rankColdState μ hs t =
      (1-Real.exp (-2*t))/2+32*Real.exp (-2*t)*integralPlus t-
      Real.exp (-6*t)*rankJClosed t-32*Real.exp (-6*t)*integralMinus t-
      Real.exp (-6*t)*(9*t^2-t/2)-t^2*(4*R t)^2/E t := by
  rw [rankColdState]
  have hJ : (∫ x in (0:ℝ)..1,
      t^2*((clockAxisJ μ 1 t x-clockAxisJ μ 0 t x)/2)) =
      -(Real.exp (-6*t)*rankJClosed t+32*Real.exp (-6*t)*integralMinus t) := by
    have h := rank_one_clockAxisJ_integral_scaled ht hh hc
    have hneg : (∫ x in (0:ℝ)..1,
        t^2*((clockAxisJ μ 1 t x-clockAxisJ μ 0 t x)/2)) =
        -(∫ x in (0:ℝ)..1,
          t^2*((clockAxisJ μ 0 t x-clockAxisJ μ 1 t x)/2)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    rw [hneg,h,rankJVolterra_eq_closed]
  have hJform : (∫ x in (0:ℝ)..1,
      t^2*(clockAxisJ μ 1 t x*(1/2)+clockAxisJ μ 0 t x*(-1/2))) =
      -(Real.exp (-6*t)*rankJClosed t+32*Real.exp (-6*t)*integralMinus t) := by
    have heq : (fun x : ℝ => t^2*(clockAxisJ μ 1 t x*(1/2)+clockAxisJ μ 0 t x*(-1/2))) =
        (fun x => t^2*((clockAxisJ μ 1 t x-clockAxisJ μ 0 t x)/2)) := by
      funext x
      ring
    rw [heq]
    exact hJ
  have hJscale : t^2*(∫ x in (0:ℝ)..1,
      clockAxisJ μ 1 t x*(1/2)+clockAxisJ μ 0 t x*(-1/2)) =
      -(Real.exp (-6*t)*rankJClosed t+32*Real.exp (-6*t)*integralMinus t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact hJform
  have hE : E t=1-Real.exp (-8*t) := by unfold E R; rfl
  have hR : R t=Real.exp (-8*t) := by rfl
  rw [cold_residual_explicit (by omega) hs ht hc,
    clockSpeedSq_rankOne_integrals μ t (by omega) hs ht hh hc]
  simp only [mul_add,mul_sub]
  rw [hJscale,hE,hR]
  field_simp [ht.ne']
  ring

theorem linF_closed_form (x y : ℝ) (hC : linC x ≠ 0) (hE : linE x ≠ 0) :
    linF x y = linE x-16*remTime x y*(linU x)^2+
      64*(remTime x y)^2*linR x/linE x := by
  have hCfac : linC x=(1-(linU x)^2)^2 := by
    unfold linC linR linU
    ring
  have hEfac : linE x=(1-(linU x)^2)*(1+(linU x)^2) := by
    unfold linE linR linU
    ring
  have hden : 1-(linU x)^2≠0 := by
    intro hz
    apply hC
    rw [hCfac,hz]
    norm_num
  have hRpow : linR x=(linU x)^4 := by
    unfold linR linU
    calc
      (1-x)^8=(1-x)^(2*4) := by norm_num
      _=((1-x)^2)^4 := by rw [pow_mul]
  have hA : linA x y=4*remTime x y*(linU x)^2/(1-(linU x)^2) := by
    unfold linA linAn
    rw [hCfac]
    rw [hRpow]
    field_simp [hden]
  have hD : linD x y=4*remTime x y*(linU x)^4/linE x := by
    unfold linD linDn
    rw [hRpow]
  have hdiff : linD x y-linA x y = -4*remTime x y*(linU x)^2/linE x := by
    rw [hA,hD,hEfac]
    field_simp [hden,hE]
    ring
  unfold linF linL
  rw [show (1/2+linD x y-linA x y)=1/2+(linD x y-linA x y) by ring]
  rw [hdiff]
  rw [hRpow]
  field_simp [hE]
  ring

end PlaneAxis
end
end Landau.Sharp
