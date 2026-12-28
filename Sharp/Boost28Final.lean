module
public import Sharp.Digits28BoostGrid
public import Sharp.Boost28Transform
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

namespace Prompt.Boost
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

theorem guarded (h : Zone x δ) (hx : x ≤ 1/16) (he : δ ≤ 9/10*x)
    (h₀ : Digits.D3.Boost.Safe x δ) : 0 ≤ guard x δ := by
  rw [← eval_guard]
  exact Digits.D3.Boost.cleared h.pos hx h.low he h₀

theorem multiplier (h : Zone x δ) :
    0 < (1+y x)*lower x δ*higher x*VH x δ*VC x δ*WH x δ*WC x δ := by
  obtain ⟨hl,hu,hv,hc,_⟩ := h.bounds
  have hy := h.y_pos
  obtain ⟨hw,hw'⟩ := (weights_pos h)
  positivity

theorem identity (h : Zone x δ) :
    guard x δ =
      (1+y x)*lower x δ*higher x*VH x δ*VC x δ*WH x δ*WC x δ *
      (8*(y x)^2/(1+y x)-amount x δ (PH x δ) (PC x δ) (WH x δ) (WC x δ)) := by
  have hy := h.y_pos
  have hu : 0 < 1+y x := by positivity
  obtain ⟨hl,hg,hv,hc,_⟩ := h.bounds
  have hw : 0 < WH x δ := (weights_pos h).1
  have hw' : 0 < WC x δ := (weights_pos h).2
  have h₁ : WH x δ-2*heat x δ = 0 := by rw [WH];ring
  have h₂ : WC x δ-2*heat x δ = 3*x^2 := by rw [WC];ring
  rw [guard,amount,h₁,h₂,RH,RC]
  rw [zero_mul,add_zero,show IC x δ = NC x δ/(lower x δ*higher x) from rfl]
  field_simp
  ring

theorem finish (h : Zone x δ) (hx : x ≤ 1/16) (he : δ ≤ 9/10*x)
    (h₀ : Digits.D3.Boost.Safe x δ) :
    amount x δ (PH x δ) (PC x δ) (WH x δ) (WC x δ) ≤
      2*((order 3+2)*x*(y x)^2/unit x) := by
  have hb := guarded h hx he h₀
  rw [identity h] at hb
  have hh := sub_nonneg.mp (nonneg_of_mul_nonneg_right hb (multiplier h))
  apply hh.trans_eq
  have hx := h.pos
  have hy := h.y_pos
  rw [show unit x = x*(1+y x) by unfold unit y;ring, Early.q3]
  field_simp
  ring

#print axioms finish

end Prompt.Boost

end Dual

end
end Landau.Sharp
