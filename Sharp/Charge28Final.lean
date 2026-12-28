module
public import Sharp.Charge28Sign
public import Sharp.Charge28Transform
public import Sharp.Digits28Grid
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

namespace Prompt
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ : ℝ}

theorem Zone.guarded (h : Zone x δ) (h₀ : Digits.D3.Safe x δ) : 0 ≤ guard x δ := by
  rw [← eval_guard]
  exact Digits.D3.cleared h.pos h.hi h.low h.top h₀

theorem Zone.multiplier (h : Zone x δ) :
    0 < (1+y x)*lower x δ*higher x*VH x δ*VC x δ*WH x δ*WC x δ := by
  obtain ⟨hl,hu,hv,hc,_⟩ := h.bounds
  have hy := h.y_pos
  obtain ⟨hw,hw'⟩ := h.weight_pos
  unfold WH WC
  positivity

theorem Zone.identity (h : Zone x δ) :
    guard x δ =
      (1+y x)*lower x δ*higher x*VH x δ*VC x δ*WH x δ*WC x δ *
      (8*(y x)^2/(1+y x)-amount x δ (PH x δ) (PC x δ) (WH x δ) (WC x δ)) := by
  have hy := h.y_pos
  have hu : 0 < 1+y x := by positivity
  obtain ⟨hl,hg,hv,hc,_⟩ := h.bounds
  have hw : 0 < WH x δ := h.weight_pos.1
  have hw' : 0 < WC x δ := h.weight_pos.2
  have h₁ : WH x δ-2*heat x δ = 3*x^3 := by rw [WH];ring
  have h₂ : WC x δ-2*heat x δ = 3*x^2 := by rw [WC];ring
  rw [guard,amount,h₁,h₂,RH,RC]
  rw [show IH x δ = NH x δ/(lower x δ*higher x) from rfl,
    show IC x δ = NC x δ/(lower x δ*higher x) from rfl]
  field_simp
  ring

theorem Zone.finish (h : Zone x δ) (h₀ : Digits.D3.Safe x δ) :
    amount x δ (PH x δ) (PC x δ) (WH x δ) (WC x δ) ≤
      2*((order 3+2)*x*(y x)^2/unit x) := by
  have hb := h.guarded h₀
  rw [h.identity] at hb
  have hh := sub_nonneg.mp (nonneg_of_mul_nonneg_right hb h.multiplier)
  apply hh.trans_eq
  have hx := h.pos
  have hy := h.y_pos
  rw [show unit x = x*(1+y x) by unfold unit y;ring, Early.q3]
  field_simp
  ring

#print axioms Zone.finish

end Prompt

end Dual

end
end Landau.Sharp
