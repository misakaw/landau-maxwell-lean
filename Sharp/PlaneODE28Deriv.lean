module
public import Sharp.PlaneODE28Volterra

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PlaneAxis

def hotModel (t : ℝ) :=
  (1-Real.exp (-2*t))/2+32*Real.exp (-2*t)*integralPlus t+
  32*Real.exp (-6*t)*integralMinus t+
  Real.exp (-6*t)*(15/2+(u t)*(-(15/2)-16*t))-
  8*t^2*(u t)^2-16*t^2*R t

def coldModel (t : ℝ) :=
  (1-Real.exp (-2*t))/2+32*Real.exp (-2*t)*integralPlus t-
  32*Real.exp (-6*t)*integralMinus t-
  Real.exp (-6*t)*(15/2+(u t)*(-(15/2)-16*t))-
  16*t^2*(R t)^2/E t

theorem rankHotState_eq_model {μ : Measure (Space 2)} {t : ℝ}
    (hs : Standard μ) (ht : 0 < t) (hh : diffusivity μ 0=0) (hc : diffusivity μ 1=2) :
    rankHotState μ hs t=hotModel t := by
  rw [rankHotState_explicit hs ht hh hc,hotModel]
  have hExp2 : Real.exp (-2*t)^2=Real.exp (-4*t) := by
    rw [show -4*t=(-2*t)+(-2*t) by ring,Real.exp_add]
    ring
  have hExp4 : Real.exp (-4*t)^2=Real.exp (-8*t) := by
    rw [show -8*t=(-4*t)+(-4*t) by ring,Real.exp_add]
    ring
  have hC : C t=(1-Real.exp (-4*t))^2 := by
    unfold C u R
    rw [← hExp4,hExp2]
    ring
  have hdiff : u t^2-R t=Real.exp (-4*t)*(1-Real.exp (-4*t)) := by
    unfold u R
    rw [hExp2,← hExp4]
    ring
  have hlt : Real.exp (-4*t)<1 := by rw [Real.exp_lt_one_iff]; linarith
  have hden : 1-Real.exp (-4*t)≠0 := ne_of_gt (sub_pos.mpr hlt)
  have hcancel : (1-Real.exp (-4*t))*(1-Real.exp (-4*t))⁻¹=1 := mul_inv_cancel₀ hden
  have hExpArg : Real.exp (-(4*t)) = Real.exp (-4*t) := by
    congr 1; ring
  have hquot : t^2*(4*(u t^2-R t))^2/C t=16*t^2*R t := by
    rw [hC,hdiff]
    field_simp [hden]
    rw [show R t=Real.exp (-8*t) by rfl,← hExp4]
    field_simp [hden]
    rw [hExpArg]
    linear_combination 16*hcancel
  have hB : rankJClosed t+(9*t^2-t/2)=15/2+(u t)*(-(15/2)-16*t) := by
    unfold rankJClosed u
    ring
  unfold u at hB
  rw [hquot]
  unfold u R
  linear_combination Real.exp (-6*t)*hB

theorem rankColdState_eq_model {μ : Measure (Space 2)} {t : ℝ}
    (hs : Standard μ) (ht : 0 < t) (hh : diffusivity μ 0=0) (hc : diffusivity μ 1=2) :
    rankColdState μ hs t=coldModel t := by
  rw [rankColdState_explicit hs ht hh hc,coldModel]
  have hB : rankJClosed t+(9*t^2-t/2)=15/2+(u t)*(-(15/2)-16*t) := by
    unfold rankJClosed u
    ring
  unfold u at hB
  unfold u
  linear_combination -(Real.exp (-6*t))*hB

end PlaneAxis
end
end Landau.Sharp
