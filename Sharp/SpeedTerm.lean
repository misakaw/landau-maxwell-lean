module
public import Sharp.SpeedShape
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Speed

variable {g L q x : ℝ}

/-- Bounded part of the anisotropic derivative after removal of its pole. -/
def regular (q g L t x : ℝ) :=
  Real.exp (-2*g*t)*(g^2-1/(2*q*t))-skew q g L t x/q + 1/(q*t)

def ceiling (q g L x : ℝ) :=
  g^2+g/q + ((3*g+1/q)*(1-x)+3*L*x/2)/q

theorem regular_bounds (hq : 0 < q) (hg : 0 ≤ g) (hL : 0 ≤ L)
    (ht : 0 < t) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ regular q g L t x ∧ regular q g L t x ≤ ceiling q g L x := by
  have he := Real.exp_le_one_iff.mpr (by nlinarith : -2*g*t ≤ 0)
  have hp := Real.exp_pos (-2*g*t)
  have hf := Real.add_one_le_exp (-2*g*t)
  have hl := skew_lower hq hg hL ht hx
  have hu := skew_upper hq hg hL ht hx
  unfold regular ceiling
  generalize Real.exp (-2*g*t) = m at he hp hf ⊢
  constructor
  · field_simp
    field_simp at hu
    linarith only [hu,he,mul_nonneg (by positivity : 0 ≤ 2*q*t*g^2) hp.le]
  field_simp
  field_simp at hl
  linarith only [hl,hf,mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 2*q^2*t*g^2),mul_le_mul_of_nonneg_left hf hq.le]

theorem free_heat (ht : 0 < t) (hx : x ∈ Icc (0:ℝ) 1) :
    Real.exp (2*t*(x-1))/t ≤ 1/t-2*(1-x)+4*t := by
  have hh := sub_nonneg.mpr hx.2
  have h : 0 ≤ 2*t*(1-x) := by positivity
  let z := 2*t*(1-x)
  have hu : Real.exp (-z) ≤ 1-z+z^2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    refine (one_div_le_one_div_of_le (by change 0 < z+1; linarith)
      (Real.add_one_le_exp z)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < z+1)]
    linarith only [pow_nonneg (show 0 ≤ z from h) 3]
  rw [show 2*t*(x-1) = -z by unfold z; ring,div_le_iff₀ ht,
    add_mul,sub_mul,div_mul_cancel₀ _ ht.ne']
  have hz : z ≤ 2*t := by unfold z; nlinarith [hx.1]
  have hv := pow_le_pow_left₀ (show 0 ≤ z from h) hz 2
  unfold z at *
  linarith only [hu,hv]

#print axioms regular_bounds
#print axioms free_heat

end Speed

end
end Landau.Sharp
