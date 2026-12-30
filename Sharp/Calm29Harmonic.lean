module
public import Sharp.Calm29Wave
public import Sharp.Crate29Axis
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Calm
variable {d : ℕ}

open Rill (β Y W R)
open Arch (cutoff)
open Dual.SplitHeat.BeamModel (beta)
open Crate (radius axis)
variable {t u S r j : ℝ}

open Crate (Curve Quota)

private theorem hval_nil (x : ℝ) : Crate.value x [] = 0 := rfl
private theorem hval_cons (x : ℝ) (v : ℤ) (w : List ℤ) :
    Crate.value x (v::w) = (v:ℝ)+x*Crate.value x w := rfl

theorem tableH (hj : 0 < j) (ht : 0 < t) :
    (axis .H).val (6*j-1) (t/radius) = band j t/t - fifth j*t^4 := by
  simp only [axis,Curve.val,Curve.unit,hval_nil,hval_cons]
  norm_num [Quota.val,Quota.frac,radius,band,series,fifth,a]
  field_simp
  ring

theorem tableH₁ (hj : 0 < j) (ht : 0 < t) :
    (axis .H₁).val (6*j-1) (t/radius) = (t*bandDot j t-band j t)/t^2 := by
  simp only [axis,Curve.val,Curve.unit,hval_nil,hval_cons]
  norm_num [Quota.val,Quota.frac,radius,bandDot,
    band,series,slope,a]
  field_simp
  ring

theorem estimateH (hd : 4 ≤ d) (ht : t ∈ Ioc (0:ℝ) (1/9)) :
    |R d t/t - (axis .H).val (6*beta d-1) (t/radius)| ≤ 2*t^4 ∧
    |(t*(β d t*(R d t+W d t))-R d t)/t^2 -
      (axis .H₁).val (6*beta d-1) (t/radius)| ≤ 12*t^4 := by
  have hj := (Dual.SplitHeat.Rectangle.small hd).1
  have h₀ := ht.1
  obtain ⟨he,hg⟩ := wave_approx hd (Ioc_subset_Icc_self ht)
  rw [tableH hj h₀,tableH₁ hj h₀]
  constructor
  · rw [show ∀ a b c : ℝ, a-(b-c)=a-b+c by intros; ring,← sub_div]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_mul,abs_pow,abs_of_pos h₀]
    have hw := mul_le_mul_of_nonneg_right (fifth_le hd) (show 0 ≤ t^4 by positivity)
    rw [← le_sub_iff_add_le,div_le_iff₀ h₀]
    linarith only [he,mul_le_mul_of_nonneg_right hw h₀.le,
      mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ t^5 by positivity),
      show 0 ≤ t^5 by positivity]
  rw [← sub_div,sub_sub_sub_comm,← mul_sub,abs_div,abs_pow,abs_of_pos h₀,
    div_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos h₀]
  linarith only [he,mul_le_mul_of_nonneg_left hg h₀.le,show 0 ≤ t^6 by positivity]

#print axioms estimateH

end Calm
end
end Landau.Sharp
