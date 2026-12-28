module
public import Sharp.HigherBeam28HeatScalar
public import Sharp.HigherBeam28ExpAsymptotic
@[expose] public section
namespace Landau.Sharp
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Dual.Delta.Axes

def heatE2 (t : ℝ) := expRem3 2 t
def heatE4 (t : ℝ) := expRem3 4 t
def heatE14 (t : ℝ) := expRem3 (14/3:ℝ) t
def heatE16 (t : ℝ) := expRem3 (16/3:ℝ) t

def heatCapBar (t : ℝ) := (32/3:ℝ) + t*(3*heatE16 t-4*heatE4 t)
def heatAn (t : ℝ) := 8*heatPhi t*(Real.exp (-4*t)-heatR t)
def heatAnBar (t : ℝ) :=
  (32/3:ℝ) - (472/9:ℝ)*t + 8*t^2*(heatE4 t-heatE16 t+14/9) - 2*t^3*(heatE4 t-heatE16 t)
def heatEBar (t : ℝ) := (16/3:ℝ) - (128/9:ℝ)*t-t^2*heatE16 t
def heatDNumBar (t : ℝ) := (8/3:ℝ)*((1-t/4)*heatR t)

def heatAnCapSlope (t : ℝ) :=
  -(472/9:ℝ) + 4*heatE4 t-3*heatE16 t +
    8*t*(heatE4 t-heatE16 t+14/9)-2*t^2*(heatE4 t-heatE16 t)
def heatDHalfNum (t : ℝ) :=
  -(70/9:ℝ)+t*(1120/27+heatE16 t/2)+
    t^2*((8/3:ℝ)*heatE16 t-256/27)-((2/3:ℝ)*t^3*heatE16 t)
def heatA0Slope (t : ℝ) := heatAnCapSlope t/heatCapBar t
def heatD0Slope (t : ℝ) := heatDHalfNum t/heatEBar t
def heatASlope (t : ℝ) := heatA0Slope t+(15/4:ℝ)/heatCapBar t
def heatDSlope (t : ℝ) := heatD0Slope t+(15/4:ℝ)*t/heatEBar t

def heatOneMinusUBar (t : ℝ) := 2-2*t-t^2*heatE2 t
def heatLowBar (t : ℝ) := (16/3:ℝ)+t*(-(8/5:ℝ)*heatE2 t+(3/5:ℝ)*heatE16 t)
def heatHighBar (t : ℝ) := (8/3:ℝ)-(40/9:ℝ)*t+
  t^2*(-(4/5:ℝ)*heatE2 t-(1/5:ℝ)*heatE16 t)
def heatUNumBar (t : ℝ) := (8/3:ℝ)-(64/9:ℝ)*t+
  t^2*(-(7/5:ℝ)*heatE2 t+3*heatE14 t-(13/5:ℝ)*heatE16 t)
def heatVNumBar (t : ℝ) := (56/9:ℝ)+
  t*(-(7/5:ℝ)*heatE2 t-heatE14 t+(7/5:ℝ)*heatE16 t)
def heatZBar (t : ℝ) := ((8/3:ℝ)*((1-t/4)*heatR t))/(3+heatR t)
def heatLFirstNum (t : ℝ) := -(25/2:ℝ)+t*(25+5*heatE2 t)+
  t^2*(10*heatE2 t-5)-(5/2:ℝ)*t^3*heatE2 t
def heatLFirstBar (t : ℝ) := heatLFirstNum t/(2*heatOneMinusUBar t)

def heatHotOneBar (t : ℝ) := -(1/4:ℝ)+heatDSlope t-heatASlope t
def heatHotTwoBar (t : ℝ) := heatHotOneBar t+(45/8:ℝ)/heatEBar t
def heatColdOneBar (t : ℝ) := (1/2:ℝ)+heatASlope t-heatDSlope t
def heatColdTwoBar (t : ℝ) := -(9/4:ℝ)+t/2-heatDSlope t
def heatColdThreeBar (t : ℝ) := -(1/4:ℝ)-heatDSlope t-
  heatZBar t+
  (3*t*((45/4:ℝ)+(15/2:ℝ)*t))/(2*(3+heatR t))

def heatLFirstTerm (t : ℝ) := 5*heatPhi t*heatu t/(1-heatu t)

theorem heatCap_factor {t : ℝ} (ht : 0 < t) :
    heatCap t = t^2*heatCapBar t := by
  unfold heatCap heatR heatCapBar heatE16 heatE4 expRem3
  rw [exp_eq_taylor3 (k:=16/3) ht.ne', exp_eq_taylor3 (k:=4) ht.ne']
  field_simp [ht.ne']; ring

theorem heatAn_factor {t : ℝ} (ht : 0 < t) :
    heatAn t = t^2*heatAnBar t := by
  unfold heatAn heatPhi heatR heatAnBar heatE4 heatE16 expRem3
  rw [exp_eq_taylor3 (k:=4) ht.ne', exp_eq_taylor3 (k:=16/3) ht.ne']
  field_simp [ht.ne']; ring

theorem heatE_factor {t : ℝ} (ht : 0 < t) :
    heatE t = t*heatEBar t := by
  unfold heatE heatR heatEBar heatE16 expRem3
  rw [exp_eq_taylor3 (k:=16/3) ht.ne']
  field_simp [ht.ne']; ring

theorem heatDNum_factor (t : ℝ) :
    (8/3:ℝ)*heatPhi t*heatR t = t*heatDNumBar t := by
  unfold heatPhi heatDNumBar
  ring

theorem heatOneMinusU_factor {t : ℝ} (ht : 0 < t) :
    1-heatu t = t*heatOneMinusUBar t := by
  unfold heatu heatOneMinusUBar heatE2
  rw [exp_eq_taylor3 (k:=2) ht.ne']
  ring

theorem heatLow_factor {t : ℝ} (ht : 0 < t) :
    heatLow t = t^2*heatLowBar t := by
  unfold heatLow heatDrift heatu heatR heatLowBar heatE2 heatE16
  rw [exp_eq_taylor3 (k:=2) ht.ne', exp_eq_taylor3 (k:=16/3) ht.ne']
  ring

theorem heatHigh_factor {t : ℝ} (ht : 0 < t) :
    heatHigh t = t*heatHighBar t := by
  unfold heatHigh heatDrift heatu heatR heatHighBar heatE2 heatE16
  rw [exp_eq_taylor3 (k:=2) ht.ne', exp_eq_taylor3 (k:=16/3) ht.ne']
  ring

theorem heatUNum_factor {t : ℝ} (ht : 0 < t) :
    heatHigh t-heatDrift t+heatMoment t = t*heatUNumBar t := by
  unfold heatHigh heatDrift heatMoment heatu heatR heatT heatUNumBar heatE2 heatE14 heatE16
  rw [exp_eq_taylor3 (k:=2) ht.ne', exp_eq_taylor3 (k:=16/3) ht.ne',
    exp_eq_taylor3 (k:=14/3) ht.ne']
  ring

theorem heatVNum_factor {t : ℝ} (ht : 0 < t) :
    heatLow t+(heatDrift t-heatMoment t)/3 = t^2*heatVNumBar t := by
  unfold heatLow heatDrift heatMoment heatu heatR heatT heatVNumBar heatE2 heatE14 heatE16
  rw [exp_eq_taylor3 (k:=2) ht.ne', exp_eq_taylor3 (k:=16/3) ht.ne',
    exp_eq_taylor3 (k:=14/3) ht.ne']
  ring

theorem heatAnCapSlope_factor (t : ℝ) :
    heatAnBar t-heatCapBar t=t*heatAnCapSlope t := by
  unfold heatAnBar heatCapBar heatAnCapSlope
  ring

theorem heatDHalfNum_factor {t : ℝ} (ht : t ≠ 0) :
    heatDNumBar t-(1/2:ℝ)*heatEBar t=t*heatDHalfNum t := by
  unfold heatDNumBar heatEBar heatDHalfNum heatR heatE16
  rw [exp_eq_taylor3 (k:=16/3) ht]
  ring

theorem heatA0_eq_bar {t : ℝ} (ht : 0 < t) (hcap : heatCapBar t ≠ 0) :
    heatA0 t = heatAnBar t/heatCapBar t := by
  change heatAn t / heatCap t = heatAnBar t / heatCapBar t
  rw [heatAn_factor ht, heatCap_factor ht]
  field_simp [ht.ne', hcap]

theorem heatD0_eq_bar {t : ℝ} (ht : 0 < t) (he : heatEBar t ≠ 0) :
    heatD0 t = heatDNumBar t/heatEBar t := by
  change ((8/3:ℝ)*heatPhi t*heatR t)/heatE t = heatDNumBar t/heatEBar t
  rw [heatDNum_factor, heatE_factor ht]
  field_simp [ht.ne', he]

theorem heatA0_sub_one_factor {t : ℝ} (ht : 0 < t) (hcap : heatCapBar t ≠ 0) :
    heatA0 t-1=t*heatA0Slope t := by
  rw [heatA0_eq_bar ht hcap]
  unfold heatA0Slope
  field_simp [hcap]
  nlinarith [heatAnCapSlope_factor t]

theorem heatD0_sub_half_factor {t : ℝ} (ht : 0 < t) (he : heatEBar t ≠ 0) :
    heatD0 t-(1/2:ℝ)=t*heatD0Slope t := by
  rw [heatD0_eq_bar ht he]
  unfold heatD0Slope
  field_simp [he]
  nlinarith [heatDHalfNum_factor ht.ne']

theorem heatA_sub_one_factor {t : ℝ} (ht : 0 < t) (hcap : heatCapBar t ≠ 0) :
    heatA t-1=t*heatASlope t := by
  have h0 : heatA0 t=1+t*heatA0Slope t := by
    linarith [heatA0_sub_one_factor ht hcap]
  rw [heatA, heatCap_factor ht, h0]
  unfold heatH heatASlope
  field_simp [ht.ne',hcap]
  ring

theorem heatD_sub_half_factor {t : ℝ} (ht : 0 < t) (he : heatEBar t ≠ 0) :
    heatD t-(1/2:ℝ)=t*heatDSlope t := by
  have h0 : heatD0 t=(1/2:ℝ)+t*heatD0Slope t := by
    linarith [heatD0_sub_half_factor ht he]
  rw [heatD, heatE_factor ht, h0]
  unfold heatH heatDSlope
  field_simp [ht.ne',he]
  ring

theorem heatHotOne_factor {t : ℝ} (ht : 0 < t)
    (hcap : heatCapBar t ≠ 0) (he : heatEBar t ≠ 0) :
    heatRate t/2+heatD t-heatA t=t*heatHotOneBar t := by
  have ha := heatA_sub_one_factor ht hcap
  have hd := heatD_sub_half_factor ht he
  unfold heatRate heatHotOneBar
  linarith

theorem heatHotTwo_factor {t : ℝ} (ht : 0 < t)
    (hcap : heatCapBar t ≠ 0) (he : heatEBar t ≠ 0) :
    heatRate t/2+heatD t-heatA t+heatVRate t/(2*heatE t)=t*heatHotTwoBar t := by
  rw [heatHotOne_factor ht hcap he, heatE_factor ht]
  unfold heatVRate heatHotTwoBar
  field_simp [ht.ne',he]
  ring

theorem heatColdTwo_factor {t : ℝ} (ht : 0 < t)
    (he : heatEBar t ≠ 0) :
    heatRate t/2-2*heatPhi t-heatD t=t*heatColdTwoBar t := by
  have hd := heatD_sub_half_factor ht he
  unfold heatRate heatPhi heatColdTwoBar
  linarith

theorem heatColdThree_factor {t : ℝ} (ht : 0 < t)
    (he : heatEBar t ≠ 0) :
    heatRate t/2-heatD t-heatZ t+
      3*(heatVRate t+2*heatH t)/(2*(3+heatR t))=t*heatColdThreeBar t := by
  have hd := heatD_sub_half_factor ht he
  have hd' : heatD t=(1/2:ℝ)+t*heatDSlope t := by linarith
  rw [hd']
  unfold heatRate heatZ heatPhi heatVRate heatH heatColdThreeBar heatZBar
  ring

theorem heatLFirst_factor {t : ℝ} (ht : 0 < t) (hu : heatOneMinusUBar t ≠ 0) :
    heatLFirstTerm t-(5/2:ℝ)=t*heatLFirstBar t := by
  have hpoly : 10*(1-t/4)*heatu t-5*heatOneMinusUBar t=t*heatLFirstNum t := by
    unfold heatu heatOneMinusUBar heatLFirstNum heatE2
    rw [exp_eq_taylor3 (k:=2) ht.ne']
    ring
  have hphi : heatPhi t=t*(1-t/4) := by unfold heatPhi; ring
  have hu' : (2-2*t-t^2*expRem3 (2:ℝ) t) ≠ 0 := by
    simpa [heatOneMinusUBar,heatE2,mul_comm] using hu
  have hu'' : 2*(1-t)-t^2*expRem3 (2:ℝ) t ≠ 0 := by
    intro hz
    apply hu'
    calc
      2-2*t-t^2*expRem3 (2:ℝ) t = 2*(1-t)-t^2*expRem3 (2:ℝ) t := by ring
      _ = 0 := hz
  unfold heatLFirstTerm heatLFirstBar
  rw [hphi]
  rw [heatOneMinusU_factor ht]
  unfold heatOneMinusUBar heatLFirstNum heatE2 heatu
  field_simp [ht.ne',hu'']
  have hExp : -(t*2)=-2*t := by ring
  rw [hExp]
  unfold heatOneMinusUBar heatLFirstNum heatE2 heatu at hpoly
  linear_combination 8*hpoly

theorem heatL_factor {t : ℝ} (ht : 0 < t)
    (hcap : heatCapBar t ≠ 0) (he : heatEBar t ≠ 0)
    (hu : heatOneMinusUBar t ≠ 0) :
    heatL t=t*(heatLFirstBar t-heatA0Slope t-3*heatD0Slope t) := by
  have hf : heatLFirstTerm t=(5/2:ℝ)+t*heatLFirstBar t := by
    linarith [heatLFirst_factor ht hu]
  have ha : heatA0 t=1+t*heatA0Slope t := by
    linarith [heatA0_sub_one_factor ht hcap]
  have hd : heatD0 t=(1/2:ℝ)+t*heatD0Slope t := by
    linarith [heatD0_sub_half_factor ht he]
  unfold heatL
  rw [← heatLFirstTerm, hf, ha, hd]
  ring

theorem heatU_norm_factor {t : ℝ} (ht : 0 < t)
    (hcap : heatCapBar t ≠ 0) (hlow : heatLowBar t ≠ 0) (hhigh : heatHighBar t ≠ 0) :
    heatU t*t^2=heatUNumBar t/(heatLowBar t*heatHighBar t)-1/heatCapBar t := by
  unfold heatU
  rw [heatUNum_factor ht, heatLow_factor ht, heatHigh_factor ht, heatCap_factor ht]
  have hprod : heatLowBar t*heatHighBar t ≠ 0 := mul_ne_zero hlow hhigh
  field_simp [ht.ne',hcap,hprod]

theorem heatV_norm_factor {t : ℝ} (ht : 0 < t)
    (he : heatEBar t ≠ 0) (hlow : heatLowBar t ≠ 0) (hhigh : heatHighBar t ≠ 0) :
    t*heatV t=heatVNumBar t/(heatLowBar t*heatHighBar t)-1/heatEBar t := by
  unfold heatV
  rw [heatVNum_factor ht, heatLow_factor ht, heatHigh_factor ht, heatE_factor ht]
  have hprod : heatLowBar t*heatHighBar t ≠ 0 := mul_ne_zero hlow hhigh
  field_simp [ht.ne',he,hprod]

theorem heatF_norm_factor {t : ℝ} (ht : 0 < t)
    (hcap : heatCapBar t ≠ 0) (he : heatEBar t ≠ 0) :
    heatF t/t^3=2*heatEBar t*(heatHotOneBar t^2+heatHotTwoBar t^2) := by
  unfold heatF F
  rw [show 1-heatR t=heatE t by rfl,
    heatHotTwo_factor ht hcap he, heatHotOne_factor ht hcap he, heatE_factor ht]
  field_simp [ht.ne']

theorem heatG_norm_factor {t : ℝ} (ht : 0 < t) (he : heatEBar t ≠ 0) :
    heatG t/t^2=(2/3:ℝ)*(heatCapBar t*(heatRate t/2+heatA t-heatD t)^2+
      (4*Real.exp (-4*t))*heatColdTwoBar t^2+
      (3+heatR t)*heatColdThreeBar t^2) := by
  unfold heatG G
  have hcap : 1+3*heatR t-4*Real.exp (-4*t)=heatCap t := by rfl
  rw [hcap, heatCap_factor ht, heatColdTwo_factor ht he, heatColdThree_factor ht he]
  field_simp [ht.ne']

theorem heatL_norm_factor {t : ℝ} (ht : 0 < t)
    (hcap : heatCapBar t ≠ 0) (he : heatEBar t ≠ 0)
    (hu : heatOneMinusUBar t ≠ 0) :
    heatL t/t=heatLFirstBar t-heatA0Slope t-3*heatD0Slope t := by
  rw [heatL_factor ht hcap he hu]
  field_simp [ht.ne']

theorem heatExp_tendsto_one (k : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-k*t)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hc : ContinuousAt (fun t : ℝ => Real.exp (-k*t)) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem heatId_tendsto :
    Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem heatE2_tendsto :
    Tendsto heatE2 (𝓝[>] (0:ℝ)) (𝓝 (-((2:ℝ)^3)/6)) := by
  change Tendsto (expRem3 (2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (-((2:ℝ)^3)/6))
  exact expRem3_tendsto (2:ℝ)

private theorem heatE4_tendsto :
    Tendsto heatE4 (𝓝[>] (0:ℝ)) (𝓝 (-((4:ℝ)^3)/6)) := by
  change Tendsto (expRem3 (4:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (-((4:ℝ)^3)/6))
  exact expRem3_tendsto (4:ℝ)

private theorem heatE14_tendsto :
    Tendsto heatE14 (𝓝[>] (0:ℝ)) (𝓝 (-((14/3:ℝ)^3)/6)) := by
  change Tendsto (expRem3 (14/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (-((14/3:ℝ)^3)/6))
  exact expRem3_tendsto (14/3:ℝ)

private theorem heatE16_tendsto :
    Tendsto heatE16 (𝓝[>] (0:ℝ)) (𝓝 (-((16/3:ℝ)^3)/6)) := by
  change Tendsto (expRem3 (16/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (-((16/3:ℝ)^3)/6))
  exact expRem3_tendsto (16/3:ℝ)

private theorem heatCapBar_tendsto :
    Tendsto heatCapBar (𝓝[>] (0:ℝ)) (𝓝 (32/3:ℝ)) := by
  have hc : Tendsto (fun t : ℝ => 3*heatE16 t-4*heatE4 t) (𝓝[>] (0:ℝ))
      (𝓝 (3*(-((16/3:ℝ)^3)/6)-4*(-((4:ℝ)^3)/6))) := by
    simpa using (heatE16_tendsto.const_mul (3:ℝ)).sub
      (heatE4_tendsto.const_mul (4:ℝ))
  have hs : Tendsto (fun t : ℝ => t*(3*heatE16 t-4*heatE4 t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.mul hc
  have hconst : Tendsto (fun _ : ℝ => (32/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (32/3:ℝ)) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => (32/3:ℝ)+t*(3*heatE16 t-4*heatE4 t))
    (𝓝[>] (0:ℝ)) (𝓝 (32/3:ℝ))
  simpa using hconst.add hs

private theorem heatEBar_tendsto :
    Tendsto heatEBar (𝓝[>] (0:ℝ)) (𝓝 (16/3:ℝ)) := by
  have ht2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 2
  have hs : Tendsto (fun t : ℝ => -(128/9:ℝ)*t-t^2*heatE16 t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(128/9:ℝ)*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using heatId_tendsto.const_mul (-(128/9:ℝ))
    have h2 : Tendsto (fun t : ℝ => t^2*heatE16 t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using ht2.mul heatE16_tendsto
    simpa using h1.sub h2
  have hconst : Tendsto (fun _ : ℝ => (16/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (16/3:ℝ)) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => (16/3:ℝ)-(128/9:ℝ)*t-t^2*heatE16 t)
    (𝓝[>] (0:ℝ)) (𝓝 (16/3:ℝ))
  simpa [sub_eq_add_neg, add_assoc, neg_mul] using hconst.add hs

private theorem heatAnBar_tendsto :
    Tendsto heatAnBar (𝓝[>] (0:ℝ)) (𝓝 (32/3:ℝ)) := by
  have ht2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 2
  have ht3 : Tendsto (fun t : ℝ => t^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 3
  have hc1 : Tendsto (fun t : ℝ => heatE4 t-heatE16 t+14/9) (𝓝[>] (0:ℝ))
      (𝓝 (-((4:ℝ)^3)/6-(-((16/3:ℝ)^3)/6)+(14/9:ℝ))) := by
    simpa using (heatE4_tendsto.sub heatE16_tendsto).add tendsto_const_nhds
  have hc2 : Tendsto (fun t : ℝ => heatE4 t-heatE16 t) (𝓝[>] (0:ℝ))
      (𝓝 (-((4:ℝ)^3)/6-(-((16/3:ℝ)^3)/6))) := by
    exact heatE4_tendsto.sub heatE16_tendsto
  have h1 : Tendsto (fun t : ℝ => -(472/9:ℝ)*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.const_mul (-(472/9:ℝ))
  have h2 : Tendsto (fun t : ℝ => 8*t^2*(heatE4 t-heatE16 t+14/9))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [mul_assoc] using (ht2.mul hc1).const_mul (8:ℝ)
  have h3 : Tendsto (fun t : ℝ => -2*t^3*(heatE4 t-heatE16 t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [mul_assoc] using (ht3.mul hc2).const_mul (-2:ℝ)
  have hconst : Tendsto (fun _ : ℝ => (32/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (32/3:ℝ)) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => (32/3:ℝ)-(472/9:ℝ)*t+
    8*t^2*(heatE4 t-heatE16 t+14/9)-2*t^3*(heatE4 t-heatE16 t))
    (𝓝[>] (0:ℝ)) (𝓝 (32/3:ℝ))
  simpa [sub_eq_add_neg, add_assoc, neg_mul] using hconst.add (h1.add (h2.add h3))

private theorem heatDNumBar_tendsto :
    Tendsto heatDNumBar (𝓝[>] (0:ℝ)) (𝓝 (8/3:ℝ)) := by
  have hlin : Tendsto (fun t : ℝ => 1-t/4) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have ht4 : Tendsto (fun t : ℝ => t/4) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using heatId_tendsto.div_const (4:ℝ)
    simpa using tendsto_const_nhds.sub ht4
  have hr : Tendsto heatR (𝓝[>] (0:ℝ)) (𝓝 1) := by
    change Tendsto (fun t : ℝ => Real.exp (-(16/3:ℝ)*t)) (𝓝[>] (0:ℝ)) (𝓝 1)
    exact heatExp_tendsto_one (16/3:ℝ)
  have hprod : Tendsto (fun t : ℝ => (1-t/4)*heatR t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using hlin.mul hr
  change Tendsto (fun t : ℝ => (8/3:ℝ)*((1-t/4)*heatR t))
    (𝓝[>] (0:ℝ)) (𝓝 (8/3:ℝ))
  have hscale := hprod.const_mul (8/3:ℝ)
  have hval : (8/3:ℝ)*1=8/3 := by norm_num
  rw [hval] at hscale
  exact hscale

private theorem heatAnCapSlope_tendsto :
    Tendsto heatAnCapSlope (𝓝[>] (0:ℝ)) (𝓝 (-(520/27:ℝ))) := by
  have ht2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 2
  have hc1 : Tendsto (fun t : ℝ => heatE4 t-heatE16 t+14/9) (𝓝[>] (0:ℝ))
      (𝓝 (-((4:ℝ)^3)/6-(-((16/3:ℝ)^3)/6)+(14/9:ℝ))) := by
    simpa using (heatE4_tendsto.sub heatE16_tendsto).add tendsto_const_nhds
  have hc2 : Tendsto (fun t : ℝ => heatE4 t-heatE16 t) (𝓝[>] (0:ℝ))
      (𝓝 (-((4:ℝ)^3)/6-(-((16/3:ℝ)^3)/6))) :=
    heatE4_tendsto.sub heatE16_tendsto
  have hconst : Tendsto (fun t : ℝ => -(472/9:ℝ)+4*heatE4 t-3*heatE16 t)
      (𝓝[>] (0:ℝ)) (𝓝 (-(472/9:ℝ)+4*(-((4:ℝ)^3)/6)-3*(-((16/3:ℝ)^3)/6))) := by
    simpa [sub_eq_add_neg, add_assoc] using tendsto_const_nhds.add
      ((heatE4_tendsto.const_mul (4:ℝ)).sub (heatE16_tendsto.const_mul (3:ℝ)))
  have h1 : Tendsto (fun t : ℝ => 8*t*(heatE4 t-heatE16 t+14/9))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [mul_assoc] using (heatId_tendsto.mul hc1).const_mul (8:ℝ)
  have h2 : Tendsto (fun t : ℝ => -2*t^2*(heatE4 t-heatE16 t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [mul_assoc] using (ht2.mul hc2).const_mul (-2:ℝ)
  have hval : -(472/9:ℝ)+4*(-((4:ℝ)^3)/6)-3*(-((16/3:ℝ)^3)/6)=-(520/27:ℝ) := by
    norm_num
  have hsum := hconst.add (h1.add h2)
  rw [hval] at hsum
  change Tendsto (fun t : ℝ => -(472/9:ℝ)+4*heatE4 t-3*heatE16 t+
    8*t*(heatE4 t-heatE16 t+14/9)-2*t^2*(heatE4 t-heatE16 t))
    (𝓝[>] (0:ℝ)) (𝓝 (-(520/27:ℝ)))
  simpa [sub_eq_add_neg, add_assoc, neg_mul] using hsum

private theorem heatDHalfNum_tendsto :
    Tendsto heatDHalfNum (𝓝[>] (0:ℝ)) (𝓝 (-(70/9:ℝ))) := by
  have ht2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 2
  have ht3 : Tendsto (fun t : ℝ => t^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 3
  have hc1 : Tendsto (fun t : ℝ => 1120/27+heatE16 t/2) (𝓝[>] (0:ℝ))
      (𝓝 ((1120/27:ℝ)+(-((16/3:ℝ)^3)/6)/2)) := by
    have hconst : Tendsto (fun _ : ℝ => (1120/27:ℝ)) (𝓝[>] (0:ℝ))
        (𝓝 (1120/27:ℝ)) := tendsto_const_nhds
    simpa using hconst.add (heatE16_tendsto.div_const (2:ℝ))
  have hc2 : Tendsto (fun t : ℝ => (8/3:ℝ)*heatE16 t-256/27) (𝓝[>] (0:ℝ))
      (𝓝 ((8/3:ℝ)*(-((16/3:ℝ)^3)/6)-256/27)) := by
    simpa using (heatE16_tendsto.const_mul (8/3:ℝ)).sub tendsto_const_nhds
  have h1 : Tendsto (fun t : ℝ => t*(1120/27+heatE16 t/2))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using heatId_tendsto.mul hc1
  have h2 : Tendsto (fun t : ℝ => t^2*((8/3:ℝ)*heatE16 t-256/27))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ht2.mul hc2
  have h3 : Tendsto (fun t : ℝ => (2/3:ℝ)*t^3*heatE16 t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [mul_assoc] using (ht3.mul heatE16_tendsto).const_mul (2/3:ℝ)
  have hconst : Tendsto (fun _ : ℝ => -(70/9:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (-(70/9:ℝ))) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => -(70/9:ℝ)+t*(1120/27+heatE16 t/2)+
    t^2*((8/3:ℝ)*heatE16 t-256/27)-(2/3:ℝ)*t^3*heatE16 t)
    (𝓝[>] (0:ℝ)) (𝓝 (-(70/9:ℝ)))
  simpa [sub_eq_add_neg, add_assoc, neg_mul] using hconst.add (h1.add (h2.sub h3))

private theorem heatOneMinusUBar_tendsto :
    Tendsto heatOneMinusUBar (𝓝[>] (0:ℝ)) (𝓝 (2:ℝ)) := by
  have ht2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 2
  have he : Tendsto (fun t : ℝ => t^2*heatE2 t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ht2.mul heatE2_tendsto
  have h1 : Tendsto (fun t : ℝ => -2*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.const_mul (-2:ℝ)
  have hconst : Tendsto (fun _ : ℝ => (2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 2) := tendsto_const_nhds
  change Tendsto (fun t : ℝ => (2:ℝ)-2*t-t^2*heatE2 t) (𝓝[>] (0:ℝ)) (𝓝 2)
  simpa [sub_eq_add_neg, add_assoc, neg_mul] using hconst.add (h1.sub he)

private theorem heatLowBar_tendsto :
    Tendsto heatLowBar (𝓝[>] (0:ℝ)) (𝓝 (16/3:ℝ)) := by
  have hc : Tendsto (fun t : ℝ => -(8/5:ℝ)*heatE2 t+(3/5:ℝ)*heatE16 t)
      (𝓝[>] (0:ℝ)) (𝓝 (-(8/5:ℝ)*(-((2:ℝ)^3)/6)+(3/5:ℝ)*(-((16/3:ℝ)^3)/6))) := by
    simpa using (heatE2_tendsto.const_mul (-(8/5:ℝ))).add
      (heatE16_tendsto.const_mul (3/5:ℝ))
  have hs : Tendsto (fun t : ℝ => t*(-(8/5:ℝ)*heatE2 t+(3/5:ℝ)*heatE16 t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using heatId_tendsto.mul hc
  have hconst : Tendsto (fun _ : ℝ => (16/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (16/3:ℝ)) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => (16/3:ℝ)+t*(-(8/5:ℝ)*heatE2 t+(3/5:ℝ)*heatE16 t))
    (𝓝[>] (0:ℝ)) (𝓝 (16/3:ℝ))
  simpa using hconst.add hs

private theorem heatHighBar_tendsto :
    Tendsto heatHighBar (𝓝[>] (0:ℝ)) (𝓝 (8/3:ℝ)) := by
  have ht2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 2
  have hc : Tendsto (fun t : ℝ => -(4/5:ℝ)*heatE2 t-(1/5:ℝ)*heatE16 t)
      (𝓝[>] (0:ℝ)) (𝓝 (-(4/5:ℝ)*(-((2:ℝ)^3)/6)-(1/5:ℝ)*(-((16/3:ℝ)^3)/6))) := by
    simpa using (heatE2_tendsto.const_mul (-(4/5:ℝ))).sub
      (heatE16_tendsto.const_mul (1/5:ℝ))
  have hlin : Tendsto (fun t : ℝ => -(40/9:ℝ)*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.const_mul (-(40/9:ℝ))
  have hquad : Tendsto (fun t : ℝ => t^2*(-(4/5:ℝ)*heatE2 t-(1/5:ℝ)*heatE16 t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ht2.mul hc
  have hconst : Tendsto (fun _ : ℝ => (8/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (8/3:ℝ)) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => (8/3:ℝ)-(40/9:ℝ)*t+
    t^2*(-(4/5:ℝ)*heatE2 t-(1/5:ℝ)*heatE16 t)) (𝓝[>] (0:ℝ)) (𝓝 (8/3:ℝ))
  simpa [sub_eq_add_neg, add_assoc, neg_mul] using hconst.add (hlin.add hquad)

private theorem heatUNumBar_tendsto :
    Tendsto heatUNumBar (𝓝[>] (0:ℝ)) (𝓝 (8/3:ℝ)) := by
  have ht2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 2
  have hc : Tendsto (fun t : ℝ => -(7/5:ℝ)*heatE2 t+3*heatE14 t-(13/5:ℝ)*heatE16 t)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(7/5:ℝ)*(-((2:ℝ)^3)/6)+3*(-((14/3:ℝ)^3)/6)-(13/5:ℝ)*(-((16/3:ℝ)^3)/6))) := by
    simpa [sub_eq_add_neg, add_assoc] using
      ((heatE2_tendsto.const_mul (-(7/5:ℝ))).add (heatE14_tendsto.const_mul (3:ℝ))).sub
        (heatE16_tendsto.const_mul (13/5:ℝ))
  have hlin : Tendsto (fun t : ℝ => -(64/9:ℝ)*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.const_mul (-(64/9:ℝ))
  have hquad : Tendsto (fun t : ℝ => t^2*(-(7/5:ℝ)*heatE2 t+3*heatE14 t-(13/5:ℝ)*heatE16 t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ht2.mul hc
  have hconst : Tendsto (fun _ : ℝ => (8/3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (8/3:ℝ)) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => (8/3:ℝ)-(64/9:ℝ)*t+
    t^2*(-(7/5:ℝ)*heatE2 t+3*heatE14 t-(13/5:ℝ)*heatE16 t))
    (𝓝[>] (0:ℝ)) (𝓝 (8/3:ℝ))
  simpa [sub_eq_add_neg, add_assoc, neg_mul] using hconst.add (hlin.add hquad)

private theorem heatVNumBar_tendsto :
    Tendsto heatVNumBar (𝓝[>] (0:ℝ)) (𝓝 (56/9:ℝ)) := by
  have hc : Tendsto (fun t : ℝ => -(7/5:ℝ)*heatE2 t-heatE14 t+(7/5:ℝ)*heatE16 t)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(7/5:ℝ)*(-((2:ℝ)^3)/6)-(-((14/3:ℝ)^3)/6)+(7/5:ℝ)*(-((16/3:ℝ)^3)/6))) := by
    simpa [sub_eq_add_neg, add_assoc] using
      ((heatE2_tendsto.const_mul (-(7/5:ℝ))).sub heatE14_tendsto).add
        (heatE16_tendsto.const_mul (7/5:ℝ))
  have hlin : Tendsto (fun t : ℝ => t*(-(7/5:ℝ)*heatE2 t-heatE14 t+(7/5:ℝ)*heatE16 t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using heatId_tendsto.mul hc
  have hconst : Tendsto (fun _ : ℝ => (56/9:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (56/9:ℝ)) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => (56/9:ℝ)+t*(-(7/5:ℝ)*heatE2 t-heatE14 t+(7/5:ℝ)*heatE16 t))
    (𝓝[>] (0:ℝ)) (𝓝 (56/9:ℝ))
  simpa using hconst.add hlin

private theorem heatLFirstNum_tendsto :
    Tendsto heatLFirstNum (𝓝[>] (0:ℝ)) (𝓝 (-(25/2:ℝ))) := by
  have ht2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 2
  have ht3 : Tendsto (fun t : ℝ => t^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.pow 3
  have hc1 : Tendsto (fun t : ℝ => (25:ℝ)+5*heatE2 t)
      (𝓝[>] (0:ℝ)) (𝓝 (25+5*(-((2:ℝ)^3)/6))) := by
    simpa using tendsto_const_nhds.add (heatE2_tendsto.const_mul (5:ℝ))
  have hc2 : Tendsto (fun t : ℝ => 10*heatE2 t-5)
      (𝓝[>] (0:ℝ)) (𝓝 (10*(-((2:ℝ)^3)/6)-5)) := by
    simpa using (heatE2_tendsto.const_mul (10:ℝ)).sub tendsto_const_nhds
  have h1 : Tendsto (fun t : ℝ => t*((25:ℝ)+5*heatE2 t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using heatId_tendsto.mul hc1
  have h2 : Tendsto (fun t : ℝ => t^2*(10*heatE2 t-5))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ht2.mul hc2
  have h3 : Tendsto (fun t : ℝ => -(5/2:ℝ)*t^3*heatE2 t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [mul_assoc] using (ht3.mul heatE2_tendsto).const_mul (-(5/2:ℝ))
  have hconst : Tendsto (fun _ : ℝ => -(25/2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (-(25/2:ℝ))) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => -(25/2:ℝ)+t*(25+5*heatE2 t)+
    t^2*(10*heatE2 t-5)-(5/2:ℝ)*t^3*heatE2 t) (𝓝[>] (0:ℝ)) (𝓝 (-(25/2:ℝ)))
  simpa [sub_eq_add_neg, add_assoc, neg_mul] using hconst.add (h1.add (h2.add h3))

private theorem heatLFirstBar_tendsto :
    Tendsto heatLFirstBar (𝓝[>] (0:ℝ)) (𝓝 (-(25/8:ℝ))) := by
  have hd : Tendsto (fun t : ℝ => 2*heatOneMinusUBar t) (𝓝[>] (0:ℝ)) (𝓝 (4:ℝ)) := by
    convert heatOneMinusUBar_tendsto.const_mul (2:ℝ) using 1
    norm_num
  have hlim := heatLFirstNum_tendsto.div hd (by norm_num : (4:ℝ) ≠ 0)
  have hval : (-(25/2:ℝ))/4=-(25/8:ℝ) := by norm_num
  rw [hval] at hlim
  change Tendsto (fun t : ℝ => heatLFirstNum t/(2*heatOneMinusUBar t))
    (𝓝[>] (0:ℝ)) (𝓝 (-(25/8:ℝ)))
  exact hlim

private theorem heatCapBar_ne_zero_eventually :
    ∀ᶠ t in 𝓝[>] (0:ℝ), heatCapBar t ≠ 0 :=
  heatCapBar_tendsto.eventually (isOpen_ne.mem_nhds (by norm_num))

private theorem heatEBar_ne_zero_eventually :
    ∀ᶠ t in 𝓝[>] (0:ℝ), heatEBar t ≠ 0 :=
  heatEBar_tendsto.eventually (isOpen_ne.mem_nhds (by norm_num))

private theorem heatOneMinusUBar_ne_zero_eventually :
    ∀ᶠ t in 𝓝[>] (0:ℝ), heatOneMinusUBar t ≠ 0 :=
  heatOneMinusUBar_tendsto.eventually (isOpen_ne.mem_nhds (by norm_num))

private theorem heatLowBar_ne_zero_eventually :
    ∀ᶠ t in 𝓝[>] (0:ℝ), heatLowBar t ≠ 0 :=
  heatLowBar_tendsto.eventually (isOpen_ne.mem_nhds (by norm_num))

private theorem heatHighBar_ne_zero_eventually :
    ∀ᶠ t in 𝓝[>] (0:ℝ), heatHighBar t ≠ 0 :=
  heatHighBar_tendsto.eventually (isOpen_ne.mem_nhds (by norm_num))

private theorem heatA0Slope_tendsto :
    Tendsto heatA0Slope (𝓝[>] (0:ℝ)) (𝓝 (-(65/36:ℝ))) := by
  have h := heatAnCapSlope_tendsto.div heatCapBar_tendsto (by norm_num : (32/3:ℝ) ≠ 0)
  have hval : (-(520/27:ℝ))/(32/3:ℝ)=-(65/36:ℝ) := by norm_num
  rw [hval] at h
  change Tendsto (fun t : ℝ => heatAnCapSlope t/heatCapBar t)
    (𝓝[>] (0:ℝ)) (𝓝 (-(65/36:ℝ)))
  exact h

private theorem heatD0Slope_tendsto :
    Tendsto heatD0Slope (𝓝[>] (0:ℝ)) (𝓝 (-(35/24:ℝ))) := by
  have h := heatDHalfNum_tendsto.div heatEBar_tendsto (by norm_num : (16/3:ℝ) ≠ 0)
  have hval : (-(70/9:ℝ))/(16/3:ℝ)=-(35/24:ℝ) := by norm_num
  rw [hval] at h
  change Tendsto (fun t : ℝ => heatDHalfNum t/heatEBar t)
    (𝓝[>] (0:ℝ)) (𝓝 (-(35/24:ℝ)))
  exact h

private theorem heatASlope_tendsto :
    Tendsto heatASlope (𝓝[>] (0:ℝ)) (𝓝 (-(1675/1152:ℝ))) := by
  have hrec : Tendsto (fun t : ℝ => (15/4:ℝ)/heatCapBar t) (𝓝[>] (0:ℝ))
      (𝓝 ((15/4:ℝ)/(32/3:ℝ))) := by
    exact tendsto_const_nhds.div heatCapBar_tendsto (by norm_num : (32/3:ℝ) ≠ 0)
  have h := heatA0Slope_tendsto.add hrec
  have hval : -(65/36:ℝ)+(15/4:ℝ)/(32/3:ℝ)=-(1675/1152:ℝ) := by norm_num
  rw [hval] at h
  change Tendsto (fun t : ℝ => heatA0Slope t+(15/4:ℝ)/heatCapBar t)
    (𝓝[>] (0:ℝ)) (𝓝 (-(1675/1152:ℝ)))
  exact h

private theorem heatDSlope_tendsto :
    Tendsto heatDSlope (𝓝[>] (0:ℝ)) (𝓝 (-(35/24:ℝ))) := by
  have hrec : Tendsto (fun t : ℝ => (15/4:ℝ)*t/heatEBar t) (𝓝[>] (0:ℝ))
      (𝓝 0) := by
    have hrat := heatId_tendsto.div heatEBar_tendsto (by norm_num : (16/3:ℝ) ≠ 0)
    simpa [div_eq_mul_inv, mul_assoc] using hrat.const_mul (15/4:ℝ)
  change Tendsto (fun t : ℝ => heatD0Slope t+(15/4:ℝ)*t/heatEBar t)
    (𝓝[>] (0:ℝ)) (𝓝 (-(35/24:ℝ)))
  have h := heatD0Slope_tendsto.add hrec
  have hval : -(35/24:ℝ)+0=-(35/24:ℝ) := by ring
  rw [hval] at h
  exact h

private theorem heatZBar_tendsto :
    Tendsto heatZBar (𝓝[>] (0:ℝ)) (𝓝 (2/3:ℝ)) := by
  have hlin : Tendsto (fun t : ℝ => 1-t/4) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have ht4 : Tendsto (fun t : ℝ => t/4) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using heatId_tendsto.div_const (4:ℝ)
    simpa using tendsto_const_nhds.sub ht4
  have hr : Tendsto heatR (𝓝[>] (0:ℝ)) (𝓝 1) := by
    change Tendsto (fun t : ℝ => Real.exp (-(16/3:ℝ)*t)) (𝓝[>] (0:ℝ)) (𝓝 1)
    exact heatExp_tendsto_one (16/3:ℝ)
  have hd : Tendsto (fun t : ℝ => 3+heatR t) (𝓝[>] (0:ℝ)) (𝓝 4) := by
    have hconst : Tendsto (fun _ : ℝ => (3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 3) := tendsto_const_nhds
    have hsum := hconst.add hr
    have hval : (3:ℝ)+1=4 := by norm_num
    rw [hval] at hsum
    exact hsum
  have hn : Tendsto (fun t : ℝ => (8/3:ℝ)*((1-t/4)*heatR t))
      (𝓝[>] (0:ℝ)) (𝓝 (8/3:ℝ)) := by
    have hprod := (hlin.mul hr).const_mul (8/3:ℝ)
    have hval : (8/3:ℝ)*(1*1)=8/3 := by norm_num
    rw [hval] at hprod
    exact hprod
  have hlim := hn.div hd (by norm_num : (4:ℝ) ≠ 0)
  have hval : (8/3:ℝ)/4=2/3 := by norm_num
  rw [hval] at hlim
  change Tendsto (fun t : ℝ => ((8/3:ℝ)*((1-t/4)*heatR t))/(3+heatR t))
    (𝓝[>] (0:ℝ)) (𝓝 (2/3:ℝ))
  exact hlim

private theorem heatHotOneBar_tendsto :
    Tendsto heatHotOneBar (𝓝[>] (0:ℝ)) (𝓝 (-(293/1152:ℝ))) := by
  have hc : Tendsto (fun _ : ℝ => -(1/4:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (-(1/4:ℝ))) :=
    tendsto_const_nhds
  have h := hc.add (heatDSlope_tendsto.sub heatASlope_tendsto)
  have hval' : -(1/4:ℝ)+(-(35/24:ℝ)-(-(1675/1152:ℝ)))=-(293/1152:ℝ) := by norm_num
  rw [hval'] at h
  change Tendsto (fun t : ℝ => -(1/4:ℝ)+heatDSlope t-heatASlope t)
    (𝓝[>] (0:ℝ)) (𝓝 (-(293/1152:ℝ)))
  simpa [sub_eq_add_neg, add_assoc] using h

private theorem heatHotTwoBar_tendsto :
    Tendsto heatHotTwoBar (𝓝[>] (0:ℝ)) (𝓝 (461/576:ℝ)) := by
  have hrec : Tendsto (fun t : ℝ => (45/8:ℝ)/heatEBar t) (𝓝[>] (0:ℝ))
      (𝓝 ((45/8:ℝ)/(16/3:ℝ))) := by
    exact tendsto_const_nhds.div heatEBar_tendsto (by norm_num : (16/3:ℝ) ≠ 0)
  have h := heatHotOneBar_tendsto.add hrec
  have hval : -(293/1152:ℝ)+(45/8:ℝ)/(16/3:ℝ)=461/576 := by norm_num
  rw [hval] at h
  change Tendsto (fun t : ℝ => heatHotOneBar t+(45/8:ℝ)/heatEBar t)
    (𝓝[>] (0:ℝ)) (𝓝 (461/576:ℝ))
  exact h

private theorem heatColdTwoBar_tendsto :
    Tendsto heatColdTwoBar (𝓝[>] (0:ℝ)) (𝓝 (-(19/24:ℝ))) := by
  have hlin : Tendsto (fun t : ℝ => t/2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.div_const (2:ℝ)
  have hc : Tendsto (fun _ : ℝ => -(9/4:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (-(9/4:ℝ))) :=
    tendsto_const_nhds
  have h := hc.add (hlin.sub heatDSlope_tendsto)
  have hval' : -(9/4:ℝ)+(0-( -(35/24:ℝ)))=-(19/24:ℝ) := by norm_num
  rw [hval'] at h
  change Tendsto (fun t : ℝ => -(9/4:ℝ)+t/2-heatDSlope t)
    (𝓝[>] (0:ℝ)) (𝓝 (-(19/24:ℝ)))
  simpa [sub_eq_add_neg, add_assoc] using h

private theorem heatColdThreeBar_tendsto :
    Tendsto heatColdThreeBar (𝓝[>] (0:ℝ)) (𝓝 (13/24:ℝ)) := by
  have hr : Tendsto heatR (𝓝[>] (0:ℝ)) (𝓝 1) := by
    change Tendsto (fun t : ℝ => Real.exp (-(16/3:ℝ)*t)) (𝓝[>] (0:ℝ)) (𝓝 1)
    exact heatExp_tendsto_one (16/3:ℝ)
  have hd : Tendsto (fun t : ℝ => 2*(3+heatR t)) (𝓝[>] (0:ℝ)) (𝓝 8) := by
    have hconst : Tendsto (fun _ : ℝ => (3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 3) := tendsto_const_nhds
    have hscale := (hconst.add hr).const_mul (2:ℝ)
    have hval : (2:ℝ)*(3+1)=8 := by norm_num
    rw [hval] at hscale
    exact hscale
  have hb : Tendsto (fun t : ℝ => (45/4:ℝ)+(15/2:ℝ)*t)
      (𝓝[>] (0:ℝ)) (𝓝 (45/4:ℝ)) := by
    have hlin : Tendsto (fun t : ℝ => (15/2:ℝ)*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using heatId_tendsto.const_mul (15/2:ℝ)
    simpa using tendsto_const_nhds.add hlin
  have hn : Tendsto (fun t : ℝ => 3*t*((45/4:ℝ)+(15/2:ℝ)*t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [mul_assoc] using (heatId_tendsto.mul hb).const_mul (3:ℝ)
  have hlast := hn.div hd (by norm_num : (8:ℝ) ≠ 0)
  have hc : Tendsto (fun _ : ℝ => -(1/4:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (-(1/4:ℝ))) :=
    tendsto_const_nhds
  have h := hc.sub heatDSlope_tendsto |>.sub heatZBar_tendsto |>.add hlast
  have hval : -(1/4:ℝ)-(-(35/24:ℝ))-(2/3:ℝ)+(0:ℝ)/8=13/24 := by norm_num
  rw [hval] at h
  change Tendsto (fun t : ℝ => -(1/4:ℝ)-heatDSlope t-heatZBar t+
    (3*t*((45/4:ℝ)+(15/2:ℝ)*t))/(2*(3+heatR t)))
    (𝓝[>] (0:ℝ)) (𝓝 (13/24:ℝ))
  simpa [sub_eq_add_neg, add_assoc] using h

private theorem heatA_tendsto_one :
    Tendsto heatA (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hmul : Tendsto (fun t : ℝ => t*heatASlope t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.mul heatASlope_tendsto
  have hconst : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1) := tendsto_const_nhds
  have hmodel : Tendsto (fun t : ℝ => 1+t*heatASlope t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using hconst.add hmul
  have heq : (fun t : ℝ => 1+t*heatASlope t)=ᶠ[𝓝[>] (0:ℝ)] heatA := by
    filter_upwards [heatCapBar_ne_zero_eventually,self_mem_nhdsWithin] with t hc ht
    have htpos : 0<t := by simpa using ht
    have hf := heatA_sub_one_factor htpos hc
    linarith
  exact hmodel.congr' heq

private theorem heatD_tendsto_half :
    Tendsto heatD (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
  have hmul : Tendsto (fun t : ℝ => t*heatDSlope t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.mul heatDSlope_tendsto
  have hconst : Tendsto (fun _ : ℝ => (1/2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) :=
    tendsto_const_nhds
  have hmodel : Tendsto (fun t : ℝ => (1/2:ℝ)+t*heatDSlope t)
      (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by simpa using hconst.add hmul
  have heq : (fun t : ℝ => (1/2:ℝ)+t*heatDSlope t)=ᶠ[𝓝[>] (0:ℝ)] heatD := by
    filter_upwards [heatEBar_ne_zero_eventually,self_mem_nhdsWithin] with t he ht
    have htpos : 0<t := by simpa using ht
    have hf := heatD_sub_half_factor htpos he
    linarith
  exact hmodel.congr' heq

private theorem heatRateHalf_tendsto :
    Tendsto (fun t : ℝ => heatRate t/2) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
  have hlin : Tendsto (fun t : ℝ => t/4) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using heatId_tendsto.div_const (4:ℝ)
  have hconst : Tendsto (fun _ : ℝ => (1/2:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) :=
    tendsto_const_nhds
  change Tendsto (fun t : ℝ => (1-t/2)/2) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ))
  convert hconst.sub hlin using 1
  · ext t; ring
  · norm_num

private theorem heatColdOne_tendsto :
    Tendsto (fun t : ℝ => heatRate t/2+heatA t-heatD t)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have h := (heatRateHalf_tendsto.add heatA_tendsto_one).sub heatD_tendsto_half
  have hval : (1/2:ℝ)+1-(1/2:ℝ)=1 := by norm_num
  rw [hval] at h
  exact h

private theorem heatFModel_tendsto :
    Tendsto (fun t : ℝ => 2*heatEBar t*(heatHotOneBar t^2+heatHotTwoBar t^2))
      (𝓝[>] (0:ℝ)) (𝓝 ((935933:ℝ)/124416)) := by
  have hsum : Tendsto (fun t : ℝ => heatHotOneBar t^2+heatHotTwoBar t^2)
      (𝓝[>] (0:ℝ))
      (𝓝 ((-(293/1152:ℝ))^2+(461/576:ℝ)^2)) := by
    simpa using (heatHotOneBar_tendsto.pow 2).add (heatHotTwoBar_tendsto.pow 2)
  have hprod : Tendsto (fun t : ℝ => heatEBar t*(heatHotOneBar t^2+heatHotTwoBar t^2))
      (𝓝[>] (0:ℝ)) (𝓝 ((16/3:ℝ)*((-(293/1152:ℝ))^2+(461/576:ℝ)^2))) :=
    heatEBar_tendsto.mul hsum
  have hmodel := hprod.const_mul (2:ℝ)
  have hval : (2:ℝ)*((16/3:ℝ)*((-(293/1152:ℝ))^2+(461/576:ℝ)^2))=
      (935933:ℝ)/124416 := by norm_num
  rw [hval] at hmodel
  simpa [mul_assoc] using hmodel

private theorem heatGModel_tendsto :
    Tendsto (fun t : ℝ => (2/3:ℝ)*(heatCapBar t*(heatRate t/2+heatA t-heatD t)^2+
      (4*Real.exp (-4*t))*heatColdTwoBar t^2+(3+heatR t)*heatColdThreeBar t^2))
      (𝓝[>] (0:ℝ)) (𝓝 ((1033:ℝ)/108)) := by
  have hc1 : Tendsto (fun t : ℝ => heatCapBar t*(heatRate t/2+heatA t-heatD t)^2)
      (𝓝[>] (0:ℝ)) (𝓝 ((32/3:ℝ)*1^2)) := by
    simpa using heatCapBar_tendsto.mul (heatColdOne_tendsto.pow 2)
  have hR4 : Tendsto (fun t : ℝ => Real.exp (-4*t)) (𝓝[>] (0:ℝ)) (𝓝 1) :=
    heatExp_tendsto_one (4:ℝ)
  have hc2 : Tendsto (fun t : ℝ => (4*Real.exp (-4*t))*heatColdTwoBar t^2)
      (𝓝[>] (0:ℝ)) (𝓝 ((4:ℝ)*(-(19/24:ℝ))^2)) := by
    simpa using (hR4.const_mul (4:ℝ)).mul (heatColdTwoBar_tendsto.pow 2)
  have hconst3 : Tendsto (fun _ : ℝ => (3:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 3) := tendsto_const_nhds
  have hR : Tendsto heatR (𝓝[>] (0:ℝ)) (𝓝 1) := by
    change Tendsto (fun t : ℝ => Real.exp (-(16/3:ℝ)*t)) (𝓝[>] (0:ℝ)) (𝓝 1)
    exact heatExp_tendsto_one (16/3:ℝ)
  have hsumR := hconst3.add hR
  have hvalR : (3:ℝ)+1=4 := by norm_num
  rw [hvalR] at hsumR
  have hc3 : Tendsto (fun t : ℝ => (3+heatR t)*heatColdThreeBar t^2)
      (𝓝[>] (0:ℝ)) (𝓝 ((4:ℝ)*(13/24:ℝ)^2)) := by
    simpa using hsumR.mul (heatColdThreeBar_tendsto.pow 2)
  have hsum := hc1.add (hc2.add hc3)
  have hmodel := hsum.const_mul (2/3:ℝ)
  have hval : (2/3:ℝ)*((32/3:ℝ)*1^2+((4:ℝ)*(-(19/24:ℝ))^2+(4:ℝ)*(13/24:ℝ)^2))=
      (1033:ℝ)/108 := by norm_num
  rw [hval] at hmodel
  simpa [add_assoc] using hmodel

theorem heatF_tendsto :
    Tendsto (fun t : ℝ => heatF t/t^3) (𝓝[>] (0:ℝ))
      (𝓝 ((935933:ℝ)/124416)) := by
  have heq : (fun t : ℝ => 2*heatEBar t*(heatHotOneBar t^2+heatHotTwoBar t^2)) =ᶠ[
      𝓝[>] (0:ℝ)] (fun t => heatF t/t^3) := by
    filter_upwards [heatCapBar_ne_zero_eventually,heatEBar_ne_zero_eventually,
      self_mem_nhdsWithin] with t hc he ht
    have htpos : 0<t := by simpa using ht
    exact (heatF_norm_factor htpos hc he).symm
  exact heatFModel_tendsto.congr' heq

theorem heatG_tendsto :
    Tendsto (fun t : ℝ => heatG t/t^2) (𝓝[>] (0:ℝ))
      (𝓝 ((1033:ℝ)/108)) := by
  have heq : (fun t : ℝ => (2/3:ℝ)*(heatCapBar t*(heatRate t/2+heatA t-heatD t)^2+
      (4*Real.exp (-4*t))*heatColdTwoBar t^2+(3+heatR t)*heatColdThreeBar t^2)) =ᶠ[
      𝓝[>] (0:ℝ)] (fun t => heatG t/t^2) := by
    filter_upwards [heatEBar_ne_zero_eventually,self_mem_nhdsWithin] with t he ht
    have htpos : 0<t := by simpa using ht
    exact (heatG_norm_factor htpos he).symm
  exact heatGModel_tendsto.congr' heq

theorem heatU_tendsto :
    Tendsto (fun t : ℝ => heatU t*t^2) (𝓝[>] (0:ℝ)) (𝓝 (3/32:ℝ)) := by
  have hden := heatLowBar_tendsto.mul heatHighBar_tendsto
  have hratio := heatUNumBar_tendsto.div hden (by norm_num : ((16/3:ℝ)*(8/3:ℝ)) ≠ 0)
  have hrecip : Tendsto (fun t : ℝ => (1:ℝ)/heatCapBar t)
      (𝓝[>] (0:ℝ)) (𝓝 ((1:ℝ)/(32/3:ℝ))) := by
    exact tendsto_const_nhds.div heatCapBar_tendsto (by norm_num : (32/3:ℝ) ≠ 0)
  have hmodel := hratio.sub hrecip
  have hval : ((8/3:ℝ)/((16/3:ℝ)*(8/3:ℝ)))-(1:ℝ)/(32/3:ℝ)=3/32 := by norm_num
  rw [hval] at hmodel
  have heq : (fun t : ℝ => heatUNumBar t/(heatLowBar t*heatHighBar t)-1/heatCapBar t) =ᶠ[
      𝓝[>] (0:ℝ)] (fun t => heatU t*t^2) := by
    filter_upwards [heatCapBar_ne_zero_eventually,heatLowBar_ne_zero_eventually,
      heatHighBar_ne_zero_eventually,self_mem_nhdsWithin] with t hc hl hh ht
    have htpos : 0<t := by simpa using ht
    exact (heatU_norm_factor htpos hc hl hh).symm
  exact hmodel.congr' heq

theorem heatV_tendsto :
    Tendsto (fun t : ℝ => t*heatV t) (𝓝[>] (0:ℝ)) (𝓝 (1/4:ℝ)) := by
  have hden := heatLowBar_tendsto.mul heatHighBar_tendsto
  have hratio := heatVNumBar_tendsto.div hden (by norm_num : ((16/3:ℝ)*(8/3:ℝ)) ≠ 0)
  have hrecip : Tendsto (fun t : ℝ => (1:ℝ)/heatEBar t)
      (𝓝[>] (0:ℝ)) (𝓝 ((1:ℝ)/(16/3:ℝ))) := by
    exact tendsto_const_nhds.div heatEBar_tendsto (by norm_num : (16/3:ℝ) ≠ 0)
  have hmodel := hratio.sub hrecip
  have hval : ((56/9:ℝ)/((16/3:ℝ)*(8/3:ℝ)))-(1:ℝ)/(16/3:ℝ)=1/4 := by norm_num
  rw [hval] at hmodel
  have heq : (fun t : ℝ => heatVNumBar t/(heatLowBar t*heatHighBar t)-1/heatEBar t) =ᶠ[
      𝓝[>] (0:ℝ)] (fun t => t*heatV t) := by
    filter_upwards [heatEBar_ne_zero_eventually,heatLowBar_ne_zero_eventually,
      heatHighBar_ne_zero_eventually,self_mem_nhdsWithin] with t he hl hh ht
    have htpos : 0<t := by simpa using ht
    exact (heatV_norm_factor htpos he hl hh).symm
  exact hmodel.congr' heq

theorem heatL_tendsto :
    Tendsto (fun t : ℝ => heatL t/t) (𝓝[>] (0:ℝ)) (𝓝 (55/18:ℝ)) := by
  have hmodel := heatLFirstBar_tendsto.sub heatA0Slope_tendsto
  have hmodel := hmodel.sub (heatD0Slope_tendsto.const_mul (3:ℝ))
  have hval : -(25/8:ℝ)-(-(65/36:ℝ))-3*(-(35/24:ℝ))=55/18 := by norm_num
  rw [hval] at hmodel
  have heq : (fun t : ℝ => heatLFirstBar t-heatA0Slope t-3*heatD0Slope t) =ᶠ[
      𝓝[>] (0:ℝ)] (fun t => heatL t/t) := by
    filter_upwards [heatCapBar_ne_zero_eventually,heatEBar_ne_zero_eventually,
      heatOneMinusUBar_ne_zero_eventually,self_mem_nhdsWithin] with t hc he hu ht
    have htpos : 0<t := by simpa using ht
    exact (heatL_norm_factor htpos hc he hu).symm
  exact hmodel.congr' heq

theorem heatLocal_bounds :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      heatF t ≤ (38/5:ℝ)*t^3 ∧ heatG t ≤ (48/5:ℝ)*t^2 ∧
      (8/125:ℝ) ≤ heatU t*t^2 ∧ 0 < heatV t ∧
      t*heatV t ≤ (13/50:ℝ) ∧ 3*t ≤ heatL t := by
  exact heatLocal_bounds_of_limits heatF_tendsto heatG_tendsto heatU_tendsto heatV_tendsto heatL_tendsto

#print axioms heatF_tendsto
#print axioms heatG_tendsto
#print axioms heatU_tendsto
#print axioms heatV_tendsto
#print axioms heatL_tendsto
#print axioms heatLocal_bounds

#print axioms heatCap_factor
#print axioms heatAn_factor
#print axioms heatA0_eq_bar
#print axioms heatD0_eq_bar

end Dual.Delta.Axes
end
end Landau.Sharp
