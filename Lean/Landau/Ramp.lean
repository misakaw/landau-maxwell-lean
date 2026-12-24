module

public import Landau.Weak
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Compact positive-time tests

Differences of two smooth steps approximate the indicator of a time
interval. Their derivatives recover the two endpoint values of any
continuous pairing, including non-differentiable pairings.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace Ramp

def step (a : ℝ) (n : ℕ) (x : ℝ) := Real.smoothTransition ((x-a)/scale n)
def test (a b : ℝ) (n : ℕ) (x : ℝ) := step a n x - step b n x

variable {a b x : ℝ} {F : ℝ → ℝ} (n : ℕ)

theorem smooth (a : ℝ) : ContDiff ℝ ∞ (step a n) := by
  unfold step
  simp only [div_eq_mul_inv]
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

theorem monotone (a : ℝ) : Monotone (step a n) :=
  fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) (scale_pos n).le)

theorem left (hx : x ≤ a) : step a n x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (scale_pos n).le)

theorem right (hx : a+scale n ≤ x) : step a n x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (scale_pos n)).mpr (by linarith))

theorem deriv_zero (hx : x ∉ Icc a (a+scale n)) : deriv (step a n) x = 0 := by
  by_cases h : x < a
  · have he : step a n =ᶠ[𝓝 x] (fun _ => 0) :=
      (gt_mem_nhds h).mono fun _ hy => left n (le_of_lt hy)
    rw [he.deriv_eq,deriv_const]
  · have hx' : a + scale n < x := lt_of_not_ge fun he => hx ⟨not_lt.mp h,he⟩
    have he : step a n =ᶠ[𝓝 x] (fun _ => 1) :=
      (lt_mem_nhds hx').mono fun _ hy => right n (le_of_lt hy)
    rw [he.deriv_eq,deriv_const]

theorem deriv_integral (a : ℝ) :
    (∫ x in Icc a (a+scale n), deriv (step a n) x) = 1 := by
  have h := (smooth n a).continuous_deriv (by simp)
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show a ≤ a+scale n from le_add_of_nonneg_right (scale_pos _).le),
    intervalIntegral.integral_deriv_eq_sub (fun x _ => (smooth n a).differentiable (by simp) x)
      (h.intervalIntegrable _ _),right n le_rfl,left n le_rfl,sub_zero]

theorem test_zero (hab : a ≤ b) (hx : x ∉ Icc a (b+1)) : test a b n x = 0 := by
  unfold test
  have hn := scale_le n
  by_cases h : x < a
  · rw [left n h.le,left n (h.le.trans hab),sub_zero]
  · have hx' : b+1 < x := lt_of_not_ge fun he => hx ⟨not_lt.mp h,he⟩
    rw [right n (by linarith : a+scale n ≤ x),right n (by linarith : b+scale n ≤ x),sub_self]

theorem test_valid (ha : 0 < a) (hab : a ≤ b) : TimeTest (test a b n) := by
  have hs : Function.support (test a b n) ⊆ Icc a (b+1) :=
    fun x hx => by_contra fun he => (Function.mem_support.mp hx) (test_zero n hab he)
  exact ⟨(smooth n a).sub (smooth n b),.of_support_subset_isCompact isCompact_Icc hs,
    fun x hx => ha.trans_le (show x ∈ Icc a (b+1) from closure_minimal hs isClosed_Icc hx).1⟩

theorem test_le (a b x : ℝ) : ‖test a b n x‖ ≤ 1 := by
  have h₁ : 0 ≤ step a n x := Real.smoothTransition.nonneg _
  have h₂ : 0 ≤ step b n x := Real.smoothTransition.nonneg _
  have h₃ : step a n x ≤ 1 := Real.smoothTransition.le_one _
  have h₄ : step b n x ≤ 1 := Real.smoothTransition.le_one _
  rw [Real.norm_eq_abs,abs_le]
  unfold test
  constructor <;> linarith

theorem test_stable (hab : a ≤ b) (x : ℝ) :
    ∀ᶠ n in atTop, test a b n x = (Ioc a b).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ≤ a
  · exact Eventually.of_forall fun n => by
      rw [indicator_of_notMem (fun h' : x ∈ Ioc a b => not_lt.mpr h h'.1),test,left n h,
        left n (h.trans hab),sub_zero]
  have ha : 0 < x-a := sub_pos.mpr (not_le.mp h)
  have he := scale_tendsto.eventually (gt_mem_nhds ha)
  by_cases h' : x ≤ b
  · refine he.mono fun n hn => ?_
    change scale n < x-a at hn
    rw [indicator_of_mem (show x ∈ Ioc a b from ⟨not_le.mp h,h'⟩),test,
      right n (by linarith : a+scale n ≤ x),left n h',sub_zero]
  · have hb : 0 < x-b := sub_pos.mpr (not_le.mp h')
    filter_upwards [he,scale_tendsto.eventually (gt_mem_nhds hb)] with n hn hm
    change scale n < x-a at hn
    change scale n < x-b at hm
    rw [indicator_of_notMem (fun ht : x ∈ Ioc a b => h' ht.2),test,
      right n (by linarith : a+scale n ≤ x),right n (by linarith : b+scale n ≤ x),sub_self]

theorem test_deriv (a b x : ℝ) :
    deriv (test a b n) x = deriv (step a n) x - deriv (step b n) x :=
  ((smooth n a).differentiable (by simp) x).hasDerivAt.sub
    ((smooth n b).differentiable (by simp) x).hasDerivAt |>.deriv

end Ramp
end
end Landau.Velocity
