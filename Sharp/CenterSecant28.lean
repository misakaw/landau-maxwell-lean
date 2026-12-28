module
public import Sharp.CenterTransfer28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom


variable {θ C : ℝ}

theorem secant [NeZero d] {m : ℕ} {x : Peak.Point m d}
    (hd : 2 ≤ d) (hx : Peak.Valid x) (ht : 0 < t) (hθ : 1 < θ) :
    2*(entropyAt (Peak.lawAt x) t - entropyAt (Peak.lawAt x) (θ*t)) ≤
      (θ-1)*Peak.value x t := by
  have hx' := Peak.approachable_of_valid hx
  obtain ⟨u,hu,_⟩ := Peak.slice_exists hd hx ht
  have h₀ : t < θ*t := lt_mul_of_one_lt_left ht hθ
  have hs := (Peak.convex_entropy hd hx').le_slope_of_hasDerivAt ht
    (ht.trans h₀) h₀ (Peak.derivative hd hx ht hu)
  let D := production u (prescribed (Peak.reference x) t) (order d)
  have he : Peak.value x t = (Real.exp (2*t)-1)*D := Peak.value_eq hd hx ht hu
  have hn : 0 ≤ D := nonneg_of_mul_nonneg_right
    ((Peak.nonnegative hd hx' ht).trans_eq he) (Peak.exp_pos ht)
  have hbase : 2*t*D ≤ Peak.value x t := by
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp (2*t)]) hn
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h₀)] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hθ.le))
  change -D * _ ≤ _ at hs
  linarith only [hs]

/-- Choose a forward time ratio whose difference quotient is
arbitrarily close to the derivative of log at one. -/
theorem forward (hC : C < (d:ℝ)+1) :
    ∃ θ : ℝ, 1 < θ ∧ (θ-1)*C < ((d:ℝ)+1)*Real.log θ := by
  have hp : 0 < (d:ℝ)+1 := by positivity
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (div_lt_one hp |>.mpr hC) zero_lt_one)
  have h₁ := (max_lt_iff.mp hr).1
  have h₂ := (max_lt_iff.mp hr).2
  have hi := (div_lt_iff₀ hp).mp h₁
  refine ⟨r⁻¹,one_lt_inv₀ h₂ |>.mpr hr',?_⟩
  rw [Real.log_inv]
  have hl := Real.log_le_sub_one_of_pos h₂
  have h₀ : r⁻¹-1 = (1-r)/r := by field_simp
  rw [h₀,div_mul_eq_mul_div,div_lt_iff₀ h₂]
  linarith only [mul_lt_mul_of_pos_left hi (sub_pos.mpr hr'),
    mul_le_mul_of_nonneg_left hl (mul_pos hp h₂).le]

#print axioms secant
#print axioms forward

end Center

end
end Landau.Sharp
