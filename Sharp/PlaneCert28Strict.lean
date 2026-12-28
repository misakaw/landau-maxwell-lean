module
public import Sharp.PlaneCert28Factors
public import Sharp.PlaneCert28Physical
public import Sharp.PlaneCert28IId
public import Sharp.PlaneCert28PId
public import Sharp.PlaneCert28QId
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneAxis

theorem ode_certificates (ht : 0 < t) (hu : chi t ≤ 1/5) :
    0 < linFPnum (chi t) (remainder t) ∧ 0 < linGQnum (chi t) (remainder t) := by
  obtain ⟨hl,hr⟩ := rem_bounds ht hu
  exact ⟨linFPnum_positive (chi_pos ht) hu hl hr,linGQnum_positive (chi_pos ht) hu hl hr⟩

theorem ode_comparison (ht : 0 < t) (hu : chi t ≤ 1/5) :
    linF (chi t) (remainder t) < linPprime (chi t) (remainder t) +
      4*linPbar (chi t) (remainder t)-2*linQbar (chi t) (remainder t) ∧
    linG (chi t) (remainder t) < linQprime (chi t) (remainder t) +
      4*linQbar (chi t) (remainder t)-2*linPbar (chi t) (remainder t) := by
  obtain ⟨hp,hq⟩ := ode_certificates ht hu
  obtain ⟨_,_,hC,hE⟩ := rank_one_positive_denominators (chi_pos ht) (by linarith)
  refine ⟨linP_strict_supersolution_of_certificate _ _ hC hE hp,?_⟩
  rw [← linGQ_clear _ _ hC.ne' hE.ne'] at hq
  have hR : 0 < 1+linR (chi t) := by unfold linR;positivity
  exact sub_pos.mp (pos_of_mul_pos_right hq (by positivity))

theorem strict_sqrt {a b s g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 < g)
    (h : 0 < g^2 - 4*s^2*a - 4/3*s^2*b) :
    s * Real.sqrt a + s * Real.sqrt b < g := by
  have h₁ : (s*Real.sqrt a)^2 = s^2*a := by rw [mul_pow,Real.sq_sqrt ha]
  have h₂ : (s*Real.sqrt b)^2 = s^2*b := by rw [mul_pow,Real.sq_sqrt hb]
  have hsq : (s*Real.sqrt a+s*Real.sqrt b)^2 < g^2 := by
    linarith only [h₁,h₂,h,sq_nonneg (3*(s*Real.sqrt a)-s*Real.sqrt b)]
  exact lt_of_pow_lt_pow_left₀ 2 hg.le hsq

/-- The linear rescaling of Brownian time has a strictly positive
information margin through 1 - exp(-t) = 1/5. -/
theorem strict_budget (ht : 0 < t) (hu : chi t ≤ 1/5) :
    linS (chi t)*Real.sqrt (linHotExcess (chi t)*linPactual (chi t) (remainder t)) +
    linS (chi t)*Real.sqrt (linColdExcess (chi t)*linQactual (chi t) (remainder t))
      < linGap (chi t) := by
  have hx := chi_pos ht
  obtain ⟨hl,hr⟩ := rem_bounds ht hu
  have hm := linInfoMargin_positive hx hu hl hr
  obtain ⟨h₁,h₂⟩ := envelope_positive ht hu
  obtain ⟨hg,hp,hq⟩ := scalar_positive hx hu
  obtain ⟨hbm,hbp,hC,hE⟩ := rank_one_positive_denominators hx (by linarith)
  rw [linInfoMargin_identity _ _ hbm.ne' hbp.ne' hC.ne' hE.ne'] at hm
  apply strict_sqrt (mul_pos hp h₁).le (mul_pos hq h₂).le hg
  have he := pos_of_mul_pos_right hm (by positivity)
  linarith only [he]

#print axioms ode_comparison
#print axioms strict_budget

end PlaneAxis

end
end Landau.Sharp
