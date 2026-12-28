module
public import Sharp.PlaneHeat28Clear
public import Sharp.PlaneHeat28GridBig
public import Sharp.PlaneHeat28GridLow
public import Sharp.PlaneHeat28GridHigh
public import Sharp.PlaneHeat28GridSlope
public import Sharp.PlaneHeat28GridEdge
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


theorem main_pass (hd : Domain p x y) (hy : y ≤ 12/5)
    (he : 3/25 ≤ x ∨ 3/5 ≤ 4*x+y) :
    0 ≤ numerator p x y (tariff x y) (sideTariff x) := by
  obtain ⟨hx,hu,rfl,hz,_⟩ := hd
  apply nonneg_of_mul_nonneg_right (a:=(2592:ℝ)) _ (by norm_num)
  rw [main_identity]
  rcases le_total (3/5) y with h|h
  · have hk := boxBig (x:=25/9*x) (y:=5/9*(y-3/5))
      (by positivity) (by linarith) (by linarith) (by linarith)
    convert hk using 2 <;> ring
  by_cases h' : 3/25 ≤ x
  · have h₀ : 0 ≤ 25/6*(x-3/25) := by linarith
    have h₁ : 25/6*(x-3/25) ≤ 1 := by linarith
    rcases le_total y (1/10) with h₂|h₂
    · have hk := boxLow (y:=10*y) h₀ h₁ (by positivity) (by linarith)
      convert hk using 2 <;> ring
    have hk := boxHigh (y:=2*(y-1/10)) h₀ h₁ (by linarith) (by linarith)
    convert hk using 2 <;> ring
  have hsum := he.resolve_left h'
  have hb : x < 3/25 := lt_of_not_ge h'
  have hm : 0 ≤ (4*x+y-3/5)/(4*x) := div_nonneg (by linarith) (by positivity)
  have ht : (4*x+y-3/5)/(4*x) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hk := boxSlope (x:=25/3*x) (by positivity) (by linarith) hm ht
  rw [show 3/25*(25/3*x) = x by ring,
    show 3/5-12/25*(25/3*x)*(1-(4*x+y-3/5)/(4*x)) = y by field_simp;ring] at hk
  exact hk

theorem edge_passage (hd : Domain p x y) (hu : x ≤ 3/25)
    (he : y ≤ 5/4*x^2) :
    0 ≤ numerator p x y (edgeTariff x) (sideTariff x) := by
  obtain ⟨hx,_,rfl,hz,_⟩ := hd
  have hk := boxEdge (x:=25/3*x) (y:=y/(5/4*x^2))
    (by positivity) (by linarith) (by positivity) (div_le_one_of_le₀ he (by positivity))
  rw [show 3/25*(25/3*x) = x by ring,mul_div_cancel₀ _ (by positivity : 5/4*x^2 ≠ 0)] at hk
  apply nonneg_of_mul_nonneg_right (a:=(1944:ℝ)) _ (by norm_num)
  rwa [axis_identity]

def Outside (x y : ℝ) : Prop :=
  3/25 ≤ x ∨ 3/5 ≤ 4*x+y ∨ y ≤ 5/4*x^2

theorem choose (hd : Domain p x y) (hy : y ≤ 12/5) (he : Outside x y) :
    ∃ w : ℝ, Weights p x y w (sideTariff x) := by
  have hx := hd.1
  have hz := hd.2.2.2.1
  by_cases h : 3/25 ≤ x ∨ 3/5 ≤ 4*x+y
  · exact ⟨tariff x y,weights_of_num hd (by unfold tariff;positivity)
      (by unfold tariff;linarith) (main_pass hd hy h)⟩
  push Not at h
  have he' : y ≤ 5/4*x^2 := (Or.resolve_left (Or.resolve_left he h.1.not_ge) h.2.not_ge)
  exact ⟨edgeTariff x,weights_of_num hd (by unfold edgeTariff;positivity)
    (by unfold edgeTariff;nlinarith [h.1]) (edge_passage hd h.1.le he')⟩

#print axioms choose

end PlaneHeat

end
end Landau.Sharp
