module
public import Sharp.PlaneAxis28
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PlaneAxis

/-- Convolution with an exponential kernel, used to expose the two
one-dimensional integral terms in the rank-one speed formula. -/
def dampedConv (L : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, Real.exp (L*(s-t))*f s

def sinhSlope (s : ℝ) := dslope Real.sinh 0 (8*s)

theorem sinhSlope_ne_zero (s : ℝ) : sinhSlope s ≠ 0 := by
  by_cases hs : s = 0
  · subst s
    simp [sinhSlope, dslope_same, Real.deriv_sinh]
  · have hz : 8*s ≠ 0 := mul_ne_zero (by norm_num) hs
    rw [sinhSlope, dslope_of_ne _ hz]
    simp only [slope, vsub_eq_sub, Real.sinh_zero, sub_zero, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hz) (Real.sinh_ne_zero.mpr hz)

/-- Removable extension of the thermal kernel at the origin. -/
def thermalKernel (s : ℝ) := Real.exp (-8*s) * (s/16) / sinhSlope s

theorem thermalKernel_continuous : Continuous thermalKernel := by
  have hd : Continuous (fun z : ℝ => dslope Real.sinh 0 z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      exact continuousAt_dslope_same.mpr Real.differentiableAt_sinh
    · exact (continuousAt_dslope_of_ne (f := Real.sinh) (a := 0) hz).2
        Real.continuous_sinh.continuousAt
  have hs : Continuous sinhSlope := hd.comp (by fun_prop)
  have hq : Continuous (fun s : ℝ => (s/16)/sinhSlope s) :=
    (continuous_id.div_const 16).div hs (fun s => sinhSlope_ne_zero s)
  unfold thermalKernel
  have he : Continuous (fun s : ℝ => Real.exp (-8*s)) := by fun_prop
  convert he.mul hq using 1
  · funext s
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

theorem thermalKernel_eq (s : ℝ) (hs : s ≠ 0) :
    thermalKernel s = s^2/(Real.exp (16*s)-1) := by
  have hz : 8*s ≠ 0 := mul_ne_zero (by norm_num) hs
  have hsl : sinhSlope s = Real.sinh (8*s)/(8*s) := by
    rw [sinhSlope,dslope_of_ne _ hz]
    simp [slope, vsub_eq_sub, Real.sinh_zero, smul_eq_mul]
    field_simp [hz]
  have hid : Real.exp (16*s)-1 = 2*Real.exp (8*s)*Real.sinh (8*s) := by
    have hpow : Real.exp (16*s)=Real.exp (8*s)^2 := by
      rw [show 16*s = 8*s+8*s by ring,Real.exp_add]
      ring
    have hinv : Real.exp (8*s)*Real.exp (-8*s)=1 := by
      rw [← Real.exp_add,show 8*s + -8*s = 0 by ring,Real.exp_zero]
    have hinv' : Real.exp (-8*s)*Real.exp (8*s)=1 := by simpa [mul_comm] using hinv
    rw [hpow,Real.sinh_eq]
    rw [show -(8*s) = -8*s by ring]
    linear_combination hinv'
  rw [thermalKernel,hsl,hid]
  field_simp [hs,hz,Real.exp_ne_zero]
  have hprod : Real.exp (-8*s)*Real.exp (8*s)=1 := by
    rw [← Real.exp_add,show -8*s+8*s=0 by ring,Real.exp_zero]
  have hprod' : Real.exp (8*s)*Real.exp (-8*s)=1 := by simpa [mul_comm] using hprod
  rw [show -(8*s) = -8*s by ring]
  linear_combination 16*hprod'

def kernelPlus (s : ℝ) := Real.exp (2*s)*thermalKernel s
def kernelMinus (s : ℝ) := Real.exp (-2*s)*thermalKernel s
def integralPlus (t : ℝ) := ∫ s in (0:ℝ)..t, kernelPlus s
def integralMinus (t : ℝ) := ∫ s in (0:ℝ)..t, kernelMinus s

theorem kernelPlus_continuous : Continuous kernelPlus := by
  unfold kernelPlus
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    thermalKernel_continuous

theorem kernelMinus_continuous : Continuous kernelMinus := by
  unfold kernelMinus
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    thermalKernel_continuous

theorem integralPlus_hasDerivAt (t : ℝ) :
    HasDerivAt integralPlus (kernelPlus t) t := by
  have hf := kernelPlus_continuous
  have hi := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  change HasDerivAt (fun u => ∫ s in (0:ℝ)..u, kernelPlus s) _ _
  exact hi

theorem integralMinus_hasDerivAt (t : ℝ) :
    HasDerivAt integralMinus (kernelMinus t) t := by
  have hf := kernelMinus_continuous
  have hi := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  change HasDerivAt (fun u => ∫ s in (0:ℝ)..u, kernelMinus s) _ _
  exact hi

/-- Rank-one trace speed written as a regular pair of exponential-kernel
integrals. This is the deterministic bridge from `clockCoordSpeed_explicit`
to the scalar residual ODE calculation. -/
theorem clockSpeedSq_rankOne_integrals (μ : Measure (Space 2)) (t : ℝ)
    (hd : 2 ≤ 2) (hs : Standard μ)
    (ht : 0 < t) (hh : diffusivity μ 0 = 0) (hc : diffusivity μ 1 = 2) :
    clockSpeedSq μ t = (1-Real.exp (-2*t))/t^2 +
      64*Real.exp (-2*t)/t^2*integralPlus t := by
  have hrate : relaxationRate 2 = 8 := by norm_num [relaxationRate,order]
  have hdiff : diffusivity μ 0 + diffusivity μ 1 = 2 := by rw [hh,hc]; norm_num
  have hpres0 (r : ℝ) : prescribed μ (t*r) 0 = 1-Real.exp (-8*t*r) := by
    simp [prescribed,thermalFactor,hrate,hh]
    ring_nf
  have hpres1 (r : ℝ) : prescribed μ (t*r) 1 = 1+Real.exp (-8*t*r) := by
    simp [prescribed,thermalFactor,hrate,hc]
    ring_nf
  have hpoint (r : ℝ) (hr : 0 < r) :
      clockEnergy μ t r = Real.exp (2*t*(r-1)) *
        (2/t + 64/t*thermalKernel (t*r)) := by
    have h0 := clockRootD_square hd hs ht hr (0 : Fin 2)
    have h1 := clockRootD_square hd hs ht hr (1 : Fin 2)
    rw [hpres0 r] at h0
    rw [hpres1 r] at h1
    rw [clockEnergy]
    simp only [Fin.sum_univ_two]
    have htemp : thermalKernel (t*r) =
        (t*r)^2/(Real.exp (16*t*r)-1) := by
      simpa [mul_assoc] using thermalKernel_eq (t*r) (ne_of_gt (mul_pos ht hr))
    rw [htemp]
    rw [h0,h1]
    have hsum :
        (relaxationRate 2*r)^2/4 *
            ((1-(1-Real.exp (-8*t*r)))^2/(1-Real.exp (-8*t*r))) +
          (relaxationRate 2*r)^2/4 *
            ((1-(1+Real.exp (-8*t*r)))^2/(1+Real.exp (-8*t*r))) =
          32*r^2*Real.exp (-16*t*r)/(1-Real.exp (-16*t*r)) := by
      rw [hrate]
      have hp0 : 1-Real.exp (-8*t*r) ≠ 0 := by
        have he : Real.exp (-8*t*r) < 1 := by
          rw [Real.exp_lt_one_iff]
          nlinarith
        linarith
      have hp1 : 1+Real.exp (-8*t*r) ≠ 0 := by positivity
      have he2 : Real.exp (-8*t*r)^2 = Real.exp (-16*t*r) := by
        calc
          Real.exp (-8*t*r)^2 = Real.exp (-8*t*r)*Real.exp (-8*t*r) := by ring
          _ = Real.exp ((-8*t*r)+(-8*t*r)) := by rw [← Real.exp_add]
          _ = Real.exp (-16*t*r) := by congr 1; ring
      have hp2 : 1-Real.exp (-16*t*r) ≠ 0 := by
        rw [← he2]
        have hepos : 0 < Real.exp (-8*t*r) := Real.exp_pos _
        have helt : Real.exp (-8*t*r) < 1 := by
          rw [Real.exp_lt_one_iff]
          nlinarith
        nlinarith
      have hp0' : 1-Real.exp (-(r*t*8)) ≠ 0 := by
        simpa only [show -8*t*r = -(r*t*8) by ring] using hp0
      have hp2' : 1-Real.exp (-(r*t*16)) ≠ 0 := by
        simpa only [show -16*t*r = -(r*t*16) by ring] using hp2
      field_simp [hp0,hp1,hp2,Real.exp_ne_zero]
      ring_nf
      have he2' : Real.exp (-(r*t*8))^2 = Real.exp (-(r*t*16)) := by
        simpa only [show -8*t*r = -(r*t*8) by ring,
          show -16*t*r = -(r*t*16) by ring] using he2
      simp only [he2']
      field_simp [hp0',hp2']
      rw [← he2']
      ring
    have hratio :
        32*r^2*Real.exp (-16*t*r)/(1-Real.exp (-16*t*r)) =
          32/t^2 * ((t*r)^2/(Real.exp (16*t*r)-1)) := by
      have he : Real.exp (16*t*r) ≠ 0 := Real.exp_ne_zero _
      have heprod : Real.exp (-16*t*r)*Real.exp (16*t*r)=1 := by
        rw [← Real.exp_add,show -16*t*r+16*t*r=0 by ring,Real.exp_zero]
      have hden : 1-Real.exp (-16*t*r) =
          Real.exp (-16*t*r)*(Real.exp (16*t*r)-1) := by
        calc
          1-Real.exp (-16*t*r) = Real.exp (-16*t*r)*Real.exp (16*t*r)-Real.exp (-16*t*r) := by
            rw [heprod]
          _ = Real.exp (-16*t*r)*(Real.exp (16*t*r)-1) := by ring
      rw [hden]
      field_simp [ht.ne',he]
    rw [hrate] at hsum
    rw [hrate]
    rw [hsum]
    rw [hratio]
    field_simp [ht.ne']
    ring
  have hwhole (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      clockEnergy μ t r = Real.exp (2*t*(r-1)) *
        (2/t + 64/t*thermalKernel (t*r)) := by
    rcases hr.1.eq_or_lt with hzero | hrpos
    · subst r
      have hk0 : thermalKernel (t*0)=0 := by
        simp [thermalKernel,sinhSlope,dslope_same,Real.deriv_sinh]
      rw [hk0]
      simp [clockEnergy,clockRootD,clockRoot,driftRate,prescribed,thermalFactor]
    · exact hpoint r hrpos
  rw [clockSpeedSq]
  rw [intervalIntegral.integral_congr (fun r hr => by
    have hr' : r ∈ Icc (0:ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using hr
    exact hwhole r hr')]
  have hconst : (∫ r in (0:ℝ)..1, Real.exp (2*t*(r-1))) =
      (1-Real.exp (-2*t))/(2*t) := by
    have hderiv (r : ℝ) : HasDerivAt (fun z => Real.exp (2*t*(z-1))/(2*t))
        (Real.exp (2*t*(r-1))) r := by
      have he := ((hasDerivAt_id' r).sub_const 1).const_mul (2*t) |>.exp
      convert he.div_const (2*t) using 1; field_simp [ht.ne']
    have hcont : Continuous (fun r : ℝ => Real.exp (2*t*(r-1))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
      (hcont.intervalIntegrable 0 1)]
    have he1 : 2*t*(1-1)=0 := by ring
    have he0 : 2*t*(0-1)=-(2*t) := by ring
    rw [he1,he0,Real.exp_zero]
    field_simp [ht.ne']
  have hkernel : (∫ r in (0:ℝ)..1,
      Real.exp (2*t*(r-1))*thermalKernel (t*r)) =
      Real.exp (-2*t)/t*integralPlus t := by
    rw [show (fun r : ℝ => Real.exp (2*t*(r-1))*thermalKernel (t*r)) =
        (fun r => Real.exp (-2*t)*(Real.exp (2*(t*r))*thermalKernel (t*r))) by
      funext r
      rw [show 2*t*(r-1)=(-2*t)+2*(t*r) by ring,Real.exp_add]
      ring]
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left
      (fun s : ℝ => Real.exp (2*s)*thermalKernel s) ht.ne']
    simp [integralPlus,kernelPlus,smul_eq_mul,mul_comm]
    ring
  have hexp : IntervalIntegrable (fun r : ℝ => Real.exp (2*t*(r-1))) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hkernelCont : Continuous
      (fun r : ℝ => Real.exp (2*t*(r-1))*thermalKernel (t*r)) := by
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (thermalKernel_continuous.comp (by fun_prop))
  have hkernelInt : IntervalIntegrable
      (fun r : ℝ => Real.exp (2*t*(r-1))*thermalKernel (t*r)) volume 0 1 :=
    hkernelCont.intervalIntegrable 0 1
  have hfirst : IntervalIntegrable (fun r : ℝ => (2/t)*Real.exp (2*t*(r-1))) volume 0 1 :=
    hexp.const_mul _
  have hsecond : IntervalIntegrable
      (fun r : ℝ => (64/t)*(Real.exp (2*t*(r-1))*thermalKernel (t*r))) volume 0 1 :=
    hkernelInt.const_mul _
  calc
    (∫ r in (0:ℝ)..1, Real.exp (2*t*(r-1))*(2/t+64/t*thermalKernel (t*r))) =
        (∫ r in (0:ℝ)..1, (2/t)*Real.exp (2*t*(r-1)) +
          (64/t)*(Real.exp (2*t*(r-1))*thermalKernel (t*r))) := by
      apply intervalIntegral.integral_congr
      intro r hr
      ring
    _ = (2/t)*(∫ r in (0:ℝ)..1,Real.exp (2*t*(r-1))) +
          (64/t)*(∫ r in (0:ℝ)..1,Real.exp (2*t*(r-1))*thermalKernel (t*r)) := by
      rw [intervalIntegral.integral_add hfirst hsecond,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    _ = (1-Real.exp (-2*t))/t^2+64*Real.exp (-2*t)/t^2*integralPlus t := by
      rw [hconst,hkernel]
      field_simp [ht.ne']

theorem dampedConv_hasDerivAt {L : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (dampedConv L f) (f t-L*dampedConv L f t) t := by
  let G := fun s : ℝ => Real.exp (L*s)*f s
  have hG : Continuous G := (continuous_const.mul continuous_id').rexp.mul hf
  have hInt := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
    hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have he := ((hasDerivAt_id' t).const_mul (-L)).exp
  have hprod := he.fun_mul hInt
  have heq : dampedConv L f = fun z =>
      Real.exp (-L*z) * ∫ s in (0:ℝ)..z, Real.exp (L*s)*f s := by
    funext z
    simp only [dampedConv]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change Real.exp (L*(s-z))*f s = Real.exp (-L*z)*(Real.exp (L*s)*f s)
    rw [show L*(s-z)=(-L*z)+(L*s) by ring,Real.exp_add]
    ring
  rw [heq]
  apply hprod.congr_deriv
  dsimp only [G]
  have hx : Real.exp (-L*t)*Real.exp (L*t) = 1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  change _ * _ + Real.exp (-L*t)*(Real.exp (L*t)*f t) = _
  linear_combination (f t)*hx

/-- On the short interval, `x=1-exp(-t)` and `t=x+y*x^2`.  The variable
`y` records the exact logarithmic remainder without replacing the clock by
the paper's nonlinear interior coupling. -/
def remTime (x y : ℝ) := x + y*x^2
def remH (x y : ℝ) := 1+y*x
def rescaleK (x y : ℝ) := (remH x y)⁻¹

theorem remTime_eq (x y : ℝ) : remTime x y = x * remH x y := by
  unfold remTime remH
  ring

theorem rescaleK_eq (x y : ℝ) (hx : x ≠ 0) (hH : remH x y ≠ 0) :
    rescaleK x y = x / remTime x y := by
  unfold rescaleK
  rw [remTime_eq]
  field_simp

def linU (x : ℝ) := (1-x)^2
def linR (x : ℝ) := (1-x)^8
def linS (x : ℝ) := 1-linU x
def linC (x : ℝ) := 1+linR x-2*(linU x)^2
def linE (x : ℝ) := 1-linR x
def linAn (x y : ℝ) := 4*remTime x y*((linU x)^2-linR x)
def linDn (x y : ℝ) := 4*remTime x y*linR x

/-- The unscaled ODE is for a linear terminal-time perturbation `t ↦ (1+ε)t`.
The desired entropy tangent is obtained afterward by multiplying its residual
second moments by `(x/t)^2`. -/
def linL (_x _y : ℝ) := (1:ℝ)/2
def linA (x y : ℝ) := linAn x y/linC x
def linD (x y : ℝ) := linDn x y/linE x

def linF (x y : ℝ) := 4*linE x*(linL x y+linD x y-linA x y)^2
def linG (x y : ℝ) := 2*(linC x*(linL x y+linA x y-linD x y)^2
    +2*(linU x)^2*(linL x y-2*remTime x y-linD x y)^2
    +(1+linR x)*(linL x y-linD x y-4*remTime x y*linR x/(1+linR x))^2)

def linPbar (x y : ℝ) := (remTime x y)^4*
  (31/5-22*remTime x y+46*(remTime x y)^2-49*(remTime x y)^3)
def linQbar (x y : ℝ) := (remTime x y)^3*
  (11-40*remTime x y+77*(remTime x y)^2-87*(remTime x y)^3)
def linPactual (x y : ℝ) := (rescaleK x y)^2*linPbar x y
def linQactual (x y : ℝ) := (rescaleK x y)^2*linQbar x y

theorem linear_scale_envelopes (x y : ℝ) (hH : remH x y ≠ 0) :
    linPactual x y = x^2*(remTime x y)^2*
        (31/5-22*remTime x y+46*(remTime x y)^2-49*(remTime x y)^3) ∧
    linQactual x y = x^2*remTime x y*
        (11-40*remTime x y+77*(remTime x y)^2-87*(remTime x y)^3) := by
  have hh : 1+y*x ≠ 0 := by simpa [remH] using hH
  constructor
  · unfold linPactual linPbar rescaleK remH remTime
    field_simp [hh]
  · unfold linQactual linQbar rescaleK remH remTime
    field_simp [hh]

def linPprime (x y : ℝ) :=
  4*(remTime x y)^3*
    (31/5-22*remTime x y+46*(remTime x y)^2-49*(remTime x y)^3)
    +(remTime x y)^4*(-22+92*remTime x y-147*(remTime x y)^2)
def linQprime (x y : ℝ) :=
  3*(remTime x y)^2*
    (11-40*remTime x y+77*(remTime x y)^2-87*(remTime x y)^3)
    +(remTime x y)^3*(-40+154*remTime x y-261*(remTime x y)^2)

def linFP (x y : ℝ) := linPprime x y+4*linPbar x y-2*linQbar x y-linF x y
def linGQ (x y : ℝ) := linQprime x y+4*linQbar x y-2*linPbar x y-linG x y

def linFnum (x y : ℝ) := linC x*linE x+2*linDn x y*linC x-
  2*linAn x y*linE x
def linGnum (x y : ℝ) := linC x*linE x+2*linAn x y*linE x-
  2*linDn x y*linC x
def linLLnum (x y : ℝ) := linE x*(1-4*remTime x y)-2*linDn x y
def linJnum (x y : ℝ) := linE x*(1+linR x)-
  2*linDn x y*(1+linR x)-8*remTime x y*linR x*linE x

def linFPnum (x y : ℝ) :=
  (linPprime x y+4*linPbar x y-2*linQbar x y)*(linC x)^2*linE x-
    (linFnum x y)^2
def linGQnum (x y : ℝ) :=
  (linQprime x y+4*linQbar x y-2*linPbar x y)*
    (2*linC x*(linE x)^2*(1+linR x))-
    ((1+linR x)*(linGnum x y)^2+2*(linU x)^2*(1+linR x)*(linLLnum x y)^2*linC x+
      (linJnum x y)^2*linC x)

theorem linFP_clear (x y : ℝ)
    (hC : linC x ≠ 0) (hE : linE x ≠ 0) :
    (linC x)^2*linE x*linFP x y = linFPnum x y := by
  unfold linFP linF linL linD linA linFPnum linFnum linAn linDn
  field_simp [hC,hE]
  ring_nf

theorem linGQ_clear (x y : ℝ)
    (hC : linC x ≠ 0) (hE : linE x ≠ 0) :
    2*linC x*(linE x)^2*(1+linR x)*linGQ x y = linGQnum x y := by
  have hR : 1+linR x ≠ 0 := by
    unfold linR
    positivity
  unfold linGQ linG linL linD linA linGQnum linGnum linLLnum linJnum linAn linDn
  field_simp [hC,hE,hR]
  ring_nf

theorem baseline_linear_clock_tangent (x y : ℝ) (hx : x ≠ 0)
    (hH : remH x y ≠ 0) :
    linL x y = remTime x y/(2*remTime x y) := by
  have ht : remTime x y ≠ 0 := by
    rw [remTime_eq]
    exact mul_ne_zero hx hH
  unfold linL
  field_simp [ht]

end PlaneAxis
end
end Landau.Sharp
