module
public import Sharp.PlaneHeat28Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneHeat

open PlaneMix PlaneAxis PlaneBox

variable {x y p h₁ h₂ : ℝ}


theorem clear_identity (hd : Domain p x y) (ha : 0 < h₁) (hb : 0 < h₂) :
    (3*p - (hotCharge p x y h₁ + coldCharge p x y h₂))*denominator p x y h₁ h₂ =
      numerator p x y h₁ h₂ := by
  obtain ⟨hp,_⟩ := hd.p_range
  obtain ⟨hc,he,hD⟩ := hd.positive
  unfold hotCharge coldCharge hotRoom coldRoom hotJ coldJ hotOffset coldOffset hotR coldR
    denominator numerator reserve
  field_simp
  ring

theorem clear_bound (hd : Domain p x y) (ha : 0 < h₁) (hb : 0 < h₂)
    (he : 0 ≤ numerator p x y h₁ h₂) :
    hotCharge p x y h₁ + coldCharge p x y h₂ ≤ 3*p := by
  rw [← clear_identity hd ha hb] at he
  obtain ⟨hc,he',hD⟩ := hd.positive
  have hp := hd.p_range.1
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left he (by unfold denominator;positivity))

theorem offset_upper (hd : Domain p x y) : hotOffset p ≤ 1 ∧ coldOffset p x ≤ 0 := by
  obtain ⟨hp,hu⟩ := hd.p_range
  have hx := hd.1
  rw [hotOffset,coldOffset,hotDrift,coldDrift]
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,div_nonpos_of_nonpos_of_nonneg ?_
    (by positivity)⟩
  · nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hp.le) hx.le) (by positivity)

def Weights (p x y h₁ h₂ : ℝ) : Prop :=
  0 < h₁ ∧ 0 < h₂ ∧ 0 ≤ h₁/2-hotOffset p*y ∧ 0 ≤ h₂/2-coldOffset p x*y ∧
    hotCharge p x y h₁ + coldCharge p x y h₂ ≤ 3*p

theorem weights_of_num (hd : Domain p x y) (hh : 0 < h₁) (hb : 2*y ≤ h₁)
    (he : 0 ≤ numerator p x y h₁ (sideTariff x)) :
    Weights p x y h₁ (sideTariff x) := by
  have hk : 0 < sideTariff x := by unfold sideTariff;linarith only [hd.2.1]
  have hy := hd.2.2.2.1
  obtain ⟨h₁',h₂'⟩ := offset_upper hd
  exact ⟨hh,hk,by linarith only [mul_le_mul_of_nonneg_right h₁' hy,hb],
    by linarith only [hk,mul_le_mul_of_nonneg_right h₂' hy],clear_bound hd hh hk he⟩

#print axioms weights_of_num

end PlaneHeat

end
end Landau.Sharp
