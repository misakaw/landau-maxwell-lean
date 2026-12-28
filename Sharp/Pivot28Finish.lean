module
public import Sharp.Pivot28Real
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

structure Range (x r : ℝ) : Prop where
  pos : 0 < x
  hi : x ≤ 1/39
  low : 0 ≤ r
  top : r ≤ 43/100-11*x

namespace Range
theorem endpt (h : Range x r) : r ≤ 1/2 := by linarith only [h.top,h.pos]
theorem zone (h : Range x r) : Zone x (x*r) := by
  refine ⟨h.pos,by linarith only [h.hi],mul_nonneg h.pos.le h.low,?_⟩
  have hh := mul_le_mul h.hi h.endpt h.low (by norm_num)
  linarith only [hh]

theorem width_le (h : Range x r) : x*r ≤ 1/200 := by
  have hh := mul_le_mul_of_nonneg_left h.top h.pos.le
  nlinarith only [hh,sq_nonneg (2200*x-43)]

theorem shifted (h : Range x r) : 0 < shift x r := by
  unfold shift
  linarith only [h.top,h.hi,h.pos]

theorem positive (h : Range x r) :
    0 < win x r ∧ 0 < extra x r ∧ 0 < cold x r := by
  have he : 0 < extra x r :=
    mul_pos (by linarith only [h.hi,h.endpt]) (pow_pos h.pos 2)
  have hw : 0 < win x r := mul_pos (by norm_num) (heat_pos h.zone)
  exact ⟨hw,he,add_pos hw he⟩

theorem multiplier (h : Range x r) :
    0 < (1+y x)*lower x (x*r)*higher x*VH x (x*r)*VC x (x*r)*win x r*cold x r := by
  obtain ⟨hl,hu,hv,hc,_⟩ := h.zone.bounds
  have hy := h.zone.y_pos
  obtain ⟨hw,_,hw'⟩ := h.positive
  positivity

theorem identity (h : Range x r) :
    net x r =
      (1+y x)*lower x (x*r)*higher x*VH x (x*r)*VC x (x*r)*win x r*cold x r *
      (8*(y x)^2/(1+y x)-
        (amount x (x*r) (shift x r) (topH x (x*r) (shift x r))
          (topC x (x*r) (shift x r)) (win x r) (cold x r)+2*shift x r*limit x r)) := by
  have hy := h.zone.y_pos
  have hu : 0 < 1+y x := by positivity
  obtain ⟨hl,hg,hv,hc,_⟩ := h.zone.bounds
  obtain ⟨hw,_,hw'⟩ := h.positive
  have h₁ : win x r-2*heat x (x*r) = 0 := sub_self _
  have h₂ : cold x r-2*heat x (x*r) = extra x r := by rw [cold,win];ring
  rw [net,amount,h₁,h₂,zero_mul,add_zero]
  simp only [RH,RC]
  rw [show IC x (x*r) = NC x (x*r)/(lower x (x*r)*higher x) from rfl]
  field_simp
  ring

theorem finish (h : Range x r) :
    amount x (x*r) (shift x r) (topH x (x*r) (shift x r))
        (topC x (x*r) (shift x r)) (win x r) (cold x r)+2*shift x r*limit x r ≤
      2*((order 3+2)*x*(y x)^2/unit x) := by
  have hb := Digits.D3.Pivot.Bar.valid h.pos.le h.hi h.low h.endpt
  rw [eval_net,h.identity] at hb
  have hh := sub_nonneg.mp (nonneg_of_mul_nonneg_right hb h.multiplier)
  apply hh.trans_eq
  have hx := h.pos
  have hy := h.zone.y_pos
  rw [show unit x = x*(1+y x) by unfold unit y;ring,Early.q3]
  field_simp
  ring

theorem coefficient (h : Range x r) (k i : Fin 3) :
    0 ≤ 1/weights k (win x r) (cold x r) i-2*heat x (x*r)+(0 : Space 3) i := by
  by_cases hi : i = k
  · simp [weights,axis,hi,win]
  have hh := h.positive.2.1
  simp [weights,axis,hi,cold,win]
  linarith only [hh]

end Range

#print axioms Range.finish
#print axioms Range.coefficient

end Prompt.Pivot

end Dual

end
end Landau.Sharp
