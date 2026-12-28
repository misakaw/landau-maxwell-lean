module
public import Sharp.Drift28Axes
public import Sharp.AxialForcing
public import Sharp.CooperativeBound
public import Sharp.HigherBeam28HeatZero
@[expose] public section
namespace Landau.Sharp
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Dual.Delta.Axes

def heatPhi (t : ℝ) := t - t^2/4
def heatRate (t : ℝ) := 1 - t/2
def heatH (t : ℝ) := (15/4:ℝ)*t^3
def heatVRate (t : ℝ) := (45/4:ℝ)*t^2
def heatu (t : ℝ) := Real.exp (-2*t)
def heatR (t : ℝ) := Real.exp (-(16/3:ℝ)*t)
def heatT (t : ℝ) := Real.exp (-(14/3:ℝ)*t)
def heatCap (t : ℝ) := 1 + 3*heatR t - 4*Real.exp (-4*t)
def heatE (t : ℝ) := 1 - heatR t
def heatA0 (t : ℝ) :=
  8*heatPhi t*(Real.exp (-4*t)-heatR t)/heatCap t
def heatD0 (t : ℝ) := (8/3:ℝ)*heatPhi t*heatR t/heatE t
def heatA (t : ℝ) := heatA0 t + heatH t/heatCap t
def heatD (t : ℝ) := heatD0 t + heatH t/heatE t
def heatDrift (t : ℝ) := (heatu t-heatR t)/(5/3:ℝ)
def heatLow (t : ℝ) := (1-heatu t)-heatDrift t
def heatHigh (t : ℝ) := (1-heatu t)+heatDrift t/3
def heatMoment (t : ℝ) := 3*(heatT t-heatR t)
def heatZ (t : ℝ) := (8/3:ℝ)*heatPhi t*heatR t/(3+heatR t)

def heatF (t : ℝ) :=
  F (heatR t) (heatRate t) (heatA t) (heatD t) (heatVRate t)
def heatG (t : ℝ) :=
  G 3 (heatR t) (heatPhi t) (heatRate t) (4*Real.exp (-4*t))
    (heatA t) (heatD t) (heatZ t) (heatH t) (heatVRate t)
def heatRhsP (p q f : ℝ) := -4*p+2*q+f
def heatRhsQ (p q g : ℝ) := -(8/3:ℝ)*q+(2/3:ℝ)*p+g

def heatU (t : ℝ) :=
  (heatHigh t-heatDrift t+heatMoment t)/(heatLow t*heatHigh t)-1/heatCap t
def heatV (t : ℝ) :=
  (heatLow t+(heatDrift t-heatMoment t)/3)/(heatLow t*heatHigh t)-1/heatE t
def heatL (t : ℝ) :=
  5*heatPhi t*heatu t/(1-heatu t)-heatA0 t-3*heatD0 t

def heatPBar (t : ℝ) := (89/25:ℝ)*t^4
def heatQBar (t : ℝ) := (81/25:ℝ)*t^3

theorem heatPBar_deriv (t : ℝ) : HasDerivAt heatPBar ((356/25:ℝ)*t^3) t := by
  change HasDerivAt (fun x : ℝ => (89/25:ℝ)*x^4) ((356/25:ℝ)*t^3) t
  convert (((hasDerivAt_id' t).pow 4).const_mul (89/25:ℝ)) using 1
  ring_nf

theorem heatQBar_deriv (t : ℝ) : HasDerivAt heatQBar ((243/25:ℝ)*t^2) t := by
  change HasDerivAt (fun x : ℝ => (81/25:ℝ)*x^3) ((243/25:ℝ)*t^2) t
  convert (((hasDerivAt_id' t).pow 3).const_mul (81/25:ℝ)) using 1
  ring_nf

/-- The exact leading coefficients needed by the local certificate imply all
five rational source, chord, and budget bounds on one common right-neighborhood. -/
theorem heatLocal_bounds_of_limits
    (hF : Tendsto (fun t : ℝ => heatF t/t^3) (𝓝[>] (0:ℝ))
      (𝓝 ((935933:ℝ)/124416)))
    (hG : Tendsto (fun t : ℝ => heatG t/t^2) (𝓝[>] (0:ℝ))
      (𝓝 ((1033:ℝ)/108)))
    (hU : Tendsto (fun t : ℝ => heatU t*t^2) (𝓝[>] (0:ℝ))
      (𝓝 ((3:ℝ)/32)))
    (hV : Tendsto (fun t : ℝ => t*heatV t) (𝓝[>] (0:ℝ)) (𝓝 (1/4:ℝ)))
    (hL : Tendsto (fun t : ℝ => heatL t/t) (𝓝[>] (0:ℝ)) (𝓝 ((55:ℝ)/18))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      heatF t ≤ (38/5:ℝ)*t^3 ∧ heatG t ≤ (48/5:ℝ)*t^2 ∧
      (8/125:ℝ) ≤ heatU t*t^2 ∧ 0 < heatV t ∧
      t*heatV t ≤ (13/50:ℝ) ∧ 3*t ≤ heatL t := by
  have hFev : ∀ᶠ t in 𝓝[>] (0:ℝ), heatF t/t^3 < (38/5:ℝ) :=
    hF.eventually (isOpen_Iio.mem_nhds (by norm_num))
  have hGev : ∀ᶠ t in 𝓝[>] (0:ℝ), heatG t/t^2 < (48/5:ℝ) :=
    hG.eventually (isOpen_Iio.mem_nhds (by norm_num))
  have hUev : ∀ᶠ t in 𝓝[>] (0:ℝ), (8/125:ℝ) < heatU t*t^2 :=
    hU.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  have hVlo : ∀ᶠ t in 𝓝[>] (0:ℝ), (1/5:ℝ) < t*heatV t :=
    hV.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  have hVhi : ∀ᶠ t in 𝓝[>] (0:ℝ), t*heatV t < (13/50:ℝ) :=
    hV.eventually (isOpen_Iio.mem_nhds (by norm_num))
  have hLev : ∀ᶠ t in 𝓝[>] (0:ℝ), (3:ℝ) < heatL t/t :=
    hL.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  filter_upwards [hFev,hGev,hUev,hVlo,hVhi,hLev,self_mem_nhdsWithin]
    with t hf hg hu hvlo hvhi hl ht
  have htpos : 0 < t := by simpa using ht
  have hf' : heatF t ≤ (38/5:ℝ)*t^3 := by
    have hh := (div_lt_iff₀ (pow_pos htpos 3)).mp hf
    exact hh.le
  have hg' : heatG t ≤ (48/5:ℝ)*t^2 := by
    have hh := (div_lt_iff₀ (pow_pos htpos 2)).mp hg
    exact hh.le
  have hu' : (8/125:ℝ) ≤ heatU t*t^2 := hu.le
  have hv' : 0 < heatV t := by
    by_contra hn
    have hmul : t*heatV t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le (le_of_not_gt hn)
    linarith
  have hl' : 3*t ≤ heatL t := by
    exact (lt_div_iff₀ htpos).mp hl |>.le
  exact ⟨hf',hg',hu',hv',hvhi.le,hl'⟩

/-- Scalar forcing bounds imply the two explicit polynomial ODE supersolutions. -/
theorem heatODE_below_polynomial {T : ℝ} {P Q : ℝ → ℝ}
    (hT0 : 0 < T) (hT : T ≤ 1/10)
    (hPcont : ContinuousOn P (Icc 0 T)) (hQcont : ContinuousOn Q (Icc 0 T))
    (hP0 : P 0 = 0) (hQ0 : Q 0 = 0)
    (hPder : ∀ t ∈ Ioc 0 T,
      HasDerivAt P (heatRhsP (P t) (Q t) (heatF t)) t)
    (hQder : ∀ t ∈ Ioc 0 T,
      HasDerivAt Q (heatRhsQ (P t) (Q t) (heatG t)) t)
    (hF : ∀ t ∈ Ioc 0 T, heatF t ≤ (38/5:ℝ)*t^3)
    (hG : ∀ t ∈ Ioc 0 T, heatG t ≤ (48/5:ℝ)*t^2) :
    (∀ t ∈ Icc 0 T, P t ≤ heatPBar t) ∧
    (∀ t ∈ Icc 0 T, Q t ≤ heatQBar t) := by
  have hpcont : ContinuousOn heatPBar (Icc 0 T) := by
    change ContinuousOn (fun x : ℝ => (89/25:ℝ)*x^4) (Icc 0 T)
    fun_prop
  have hqcont : ContinuousOn heatQBar (Icc 0 T) := by
    change ContinuousOn (fun x : ℝ => (81/25:ℝ)*x^3) (Icc 0 T)
    fun_prop
  have hpdiff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ P t := by
    intro t ht; exact (hPder t ht).differentiableAt
  have hqdiff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ Q t := by
    intro t ht; exact (hQder t ht).differentiableAt
  have hpbdiff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ heatPBar t := by
    intro t ht; exact (heatPBar_deriv t).differentiableAt
  have hqbdiff : ∀ t ∈ Ioc 0 T, DifferentiableAt ℝ heatQBar t := by
    intro t ht; exact (heatQBar_deriv t).differentiableAt
  have hpineq : ∀ t ∈ Ioc 0 T,
      deriv P t ≤ heatRhsP (P t) (Q t) (heatF t) := by
    intro t ht; rw [(hPder t ht).deriv]
  have hqineq : ∀ t ∈ Ioc 0 T,
      deriv Q t ≤ heatRhsQ (P t) (Q t) (heatG t) := by
    intro t ht; rw [(hQder t ht).deriv]
  have hpbar : ∀ t ∈ Ioc 0 T,
      heatRhsP (heatPBar t) (heatQBar t) (heatF t) < deriv heatPBar t := by
    intro t ht
    have hsource := hF t ht
    have htpos : 0 < t := ht.1
    rw [(heatPBar_deriv t).deriv]
    dsimp [heatRhsP,heatPBar,heatQBar]
    nlinarith [sq_nonneg t, mul_pos htpos htpos]
  have hqbar : ∀ t ∈ Ioc 0 T,
      heatRhsQ (heatPBar t) (heatQBar t) (heatG t) < deriv heatQBar t := by
    intro t ht
    have hsource := hG t ht
    have htpos : 0 < t := ht.1
    have htsmall : t ≤ (1:ℝ)/10 := ht.2.trans hT
    have ht2upper : t^2 ≤ (1:ℝ)/100 := by nlinarith [htsmall]
    have hprod : 0 ≤ t^2*((1:ℝ)/100-t^2) :=
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2upper)
    have ht4 : t^4 ≤ (1:ℝ)/100*t^2 := by nlinarith [hprod]
    rw [(heatQBar_deriv t).deriv]
    dsimp [heatRhsQ,heatPBar,heatQBar]
    nlinarith [sq_nonneg t, mul_pos htpos htpos, hsource, ht4]
  have hqineq' : ∀ t ∈ Ioc 0 T,
      deriv Q t ≤ -2*(4/3:ℝ)*Q t+2*P t/3+heatG t := by
    intro t ht
    have hh := hqineq t ht
    dsimp [heatRhsQ] at hh
    nlinarith [hh]
  have hqbar' : ∀ t ∈ Ioc 0 T,
      -2*(4/3:ℝ)*heatQBar t+2*heatPBar t/3+heatG t < deriv heatQBar t := by
    intro t ht
    have hh := hqbar t ht
    dsimp [heatRhsQ] at hh
    nlinarith [hh]
  have hinitP : P 0 ≤ heatPBar 0 := by simp [hP0,heatPBar]
  have hinitQ : Q 0 ≤ heatQBar 0 := by simp [hQ0,heatQBar]
  exact cooperative_comparison (T:=T) (q:=3) (n:=4/3) hT0 (by norm_num) (by norm_num)
    hPcont hQcont hpcont hqcont hpdiff hqdiff hpbdiff hqbdiff
    hpineq hqineq' hpbar hqbar' hinitP hinitQ

theorem heatCost_le_hotCap {p u h : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hh : 0 < h) :
    heatCost p u h ≤ p/(4*h) := by
  by_cases hb : Real.sqrt (p/u) ≤ 2*h
  · rw [heatCost_restricted hb hh]
  · have hb' : 2*h ≤ Real.sqrt (p/u) := le_of_not_ge hb
    have hp' : 0 < p := by
      by_contra hn
      have hp0 : p = 0 := le_antisymm (le_of_not_gt hn) hp
      rw [hp0] at hb'
      simp only [zero_div, Real.sqrt_zero] at hb'
      linarith [hh]
    rw [heatCost_free hp' hu hb']
    have hr : 0 ≤ Real.sqrt (p/u) := Real.sqrt_nonneg _
    have hs : Real.sqrt (p/u)^2 = p/u := Real.sq_sqrt (div_nonneg hp hu.le)
    have hpEq : p = Real.sqrt (p/u)^2*u := by
      calc
        p = (p/u)*u := by field_simp [ne_of_gt hu]
        _ = Real.sqrt (p/u)^2*u := by rw [hs]
    have hsq : 0 ≤ u*(Real.sqrt (p/u)-2*h)^2/(4*h) :=
      div_nonneg (mul_nonneg hu.le (sq_nonneg _)) (by positivity)
    have hiden : p/(4*h) - (Real.sqrt (p*u)-h*u) =
        u*(Real.sqrt (p/u)-2*h)^2/(4*h) := by
      have hsqrt : Real.sqrt (p*u) = Real.sqrt (p/u)*u := by
        apply (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg hp hu.le)
          (mul_nonneg (Real.sqrt_nonneg _) hu.le)).2
        calc
          p*u = (Real.sqrt (p/u)*u)^2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hp hu.le)]
            field_simp [ne_of_gt hu]
          _ = (Real.sqrt (p/u)*u)*(Real.sqrt (p/u)*u) := by ring
      rw [hsqrt]
      field_simp [ne_of_gt hh]
      nlinarith [hpEq]
    linarith [hiden,hsq]

theorem heatCost_le_sqrt {p u h : ℝ} (hp : 0 ≤ p) (hu : 0 < u)
    (hh : 0 < h) : heatCost p u h ≤ Real.sqrt (p*u) := by
  by_cases hb : Real.sqrt (p/u) ≤ 2*h
  · rw [heatCost_restricted hb hh]
    have hr : 0 ≤ Real.sqrt (p/u) := Real.sqrt_nonneg _
    have hs : Real.sqrt (p/u)^2 = p/u := Real.sq_sqrt (div_nonneg hp hu.le)
    have hpEq : p = Real.sqrt (p/u)^2*u := by
      calc
        p = (p/u)*u := by field_simp [ne_of_gt hu]
        _ = Real.sqrt (p/u)^2*u := by rw [hs]
    have hsqrt : Real.sqrt (p*u) = Real.sqrt (p/u)*u := by
      apply (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg hp hu.le)
        (mul_nonneg (Real.sqrt_nonneg _) hu.le)).2
      calc
        p*u = (Real.sqrt (p/u)*u)^2 := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hp hu.le)]
          field_simp [ne_of_gt hu]
        _ = (Real.sqrt (p/u)*u)*(Real.sqrt (p/u)*u) := by ring
    rw [hsqrt]
    apply (div_le_iff₀ (by positivity)).2
    have hmul : 0 ≤ Real.sqrt (p/u)*(2*h-Real.sqrt (p/u)) :=
      mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hb)
    have hprod : 0 ≤ u*(Real.sqrt (p/u)*(2*h-Real.sqrt (p/u))) :=
      mul_nonneg hu.le hmul
    nlinarith [hpEq,hprod]
  · have hb' : 2*h ≤ Real.sqrt (p/u) := le_of_not_ge hb
    have hp' : 0 < p := by
      by_contra hn
      have hp0 : p = 0 := le_antisymm (le_of_not_gt hn) hp
      rw [hp0] at hb'
      simp only [zero_div, Real.sqrt_zero] at hb'
      linarith [hh]
    rw [heatCost_free hp' hu hb']
    nlinarith [mul_nonneg hh.le hu.le]

theorem heatLocalMargin_positive {t : ℝ} (ht : 0 < t)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpbar : p ≤ heatPBar t) (hqbar : q ≤ heatQBar t)
    (hu : (8/125:ℝ) ≤ heatU t*t^2)
    (hv0 : 0 < heatV t) (hv : t*heatV t ≤ (13/50:ℝ))
    (hl : 3*t ≤ heatL t) :
    0 < heatMargin 3 heatL (fun _ => p) (fun _ => q)
      heatU heatV heatH t := by
  have hpos : 0 < heatH t := by
    dsimp [heatH]; positivity
  have hu' : 0 < heatU t := by
    by_contra hn
    have huN : heatU t ≤ 0 := le_of_not_gt hn
    have hmul : heatU t*t^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg huN (sq_nonneg t)
    have hconst : 0 < (8/125:ℝ) := by norm_num
    linarith
  have hcostP := heatCost_le_hotCap hp hu' hpos
  have hcostQ := heatCost_le_sqrt hq hv0 hpos
  have hprod : 0 ≤ q*heatV t := mul_nonneg hq hv0.le
  have hrootbound : Real.sqrt (q*heatV t) ≤ (459/500:ℝ)*t := by
    have ht2 : 0 ≤ t^2 := sq_nonneg t
    have hvprod : q*heatV t ≤ heatQBar t*heatV t := mul_le_mul_of_nonneg_right hqbar hv0.le
    have hvreplace : heatQBar t*heatV t ≤ (81/25:ℝ)*(13/50:ℝ)*t^2 := by
      calc
        heatQBar t*heatV t = (81/25:ℝ)*t^2*(t*heatV t) := by
          dsimp [heatQBar]; ring
        _ ≤ (81/25:ℝ)*t^2*(13/50:ℝ) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
        _ = (81/25:ℝ)*(13/50:ℝ)*t^2 := by ring
    have hconst : (81/25:ℝ)*(13/50:ℝ) ≤ (459/500:ℝ)^2 := by norm_num
    have hsq : q*heatV t ≤ ((459/500:ℝ)*t)^2 := by
      calc
        q*heatV t ≤ heatQBar t*heatV t := hvprod
        _ ≤ (81/25:ℝ)*(13/50:ℝ)*t^2 := hvreplace
        _ ≤ ((459/500:ℝ)^2)*t^2 := mul_le_mul_of_nonneg_right hconst ht2
        _ = ((459/500:ℝ)*t)^2 := by ring
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,hsq⟩)
  have hcostQ' : heatCost q (heatV t) (heatH t) ≤ (459/500:ℝ)*t :=
    (heatCost_le_sqrt hq hv0 hpos).trans hrootbound
  have hcostP' : heatCost p (heatU t) (heatH t) ≤ (89/375:ℝ)*t := by
    have hpp : p/(4*heatH t) ≤ (89/375:ℝ)*t := by
      have hdiv : 0 < 4*heatH t := by dsimp [heatH]; positivity
      calc
        p/(4*heatH t) ≤ heatPBar t/(4*heatH t) :=
          div_le_div_of_nonneg_right hpbar (le_of_lt hdiv)
        _ = (89/375:ℝ)*t := by dsimp [heatPBar,heatH]; field_simp; ring
    exact hcostP.trans hpp
  have hm : heatMargin 3 heatL (fun _ => p) (fun _ => q) heatU heatV heatH t =
      heatL t - heatCost p (heatU t) (heatH t) - 3*heatCost q (heatV t) (heatH t) := by
    rfl
  rw [hm]
  have hconstant : 0 < 3 - (89/375:ℝ) - 3*(459/500:ℝ) := by norm_num
  nlinarith [hl,hcostP',hcostQ',hconstant,ht]

#print axioms heatODE_below_polynomial
#print axioms heatCost_le_hotCap
#print axioms heatCost_le_sqrt
#print axioms heatLocalMargin_positive

end Dual.Delta.Axes
end
end Landau.Sharp
