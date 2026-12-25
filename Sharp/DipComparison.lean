module
public import Sharp.CurveComparison
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem dip_compare {t C b : ℝ} (ht : 0 < t) (y g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 t)
    (hbal : ∀ x ∈ Icc 0 t, y x - y 0 = ∫ r in (0:ℝ)..x, g r)
    (hstat : ∀ᵐ x : ℝ, x ∈ Icc 0 t → 0 < x →
      C - b * scale x ^ 2 < (Real.exp (2*x)-1)*y x →
      2*(Real.exp (2*x)-1)*y x + (Real.exp (2*x)-1)^2 * (y x + g x/2) ≤
        C-3*b*scale x^2) :
    (Real.exp (2*t)-1)*y t ≤ C - b * scale t ^ 2 := by
  have h := curve_compare (C := C) (a := -b) (b := 0) ht y g hg hbal
  simp only [mul_zero,zero_mul,sub_zero,neg_mul,← sub_eq_add_neg] at h
  apply h
  filter_upwards [hstat] with x hx hi hp he
  linarith only [hx hi hp he]

#print axioms dip_compare

end
end Landau.Sharp
