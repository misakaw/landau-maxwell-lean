module
public import Sharp.BandCost
public import Sharp.StripCertificates
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem strip_two {ν : Curve 2} (hv : MomentFlow ν) (ht : 0 < t)
    (hm : MinDiffusion (ν 0) (31/100)) : ScaledD ν t ≤ 3 := by
  have hc : PolynomialCost ν (473/500) (-9/25) (-3/5) := by
    intro x hx n hr
    obtain ⟨hs,hu⟩ := scale_range hx
    have hp : 0 < 1-scale x := sub_pos.mpr hu
    let A := 31/100 + (1-(31/100))*scale x*(1+2*(1-scale x)/3+(1-scale x)^2/3)
    have ha : 0 < A := by unfold A; positivity
    have hf : A*scale x ≤ bandClock 2 (31/100) x := by
      rw [bandClock,(clocks_two x).1]
      unfold A scale
      exact le_of_eq (by ring)
    have hh := band_cost hv hx n hr hm ha hf
    rw [(clocks_two x).2] at hh
    have hw := strip_bound_2 hs.le hu.le
    norm_num [order,A] at hh hw ⊢
    exact hh.trans hw
  have h := curve_pass hv ht hc (by
    intro s hs he
    nlinarith [mul_nonneg hs (sub_nonneg.mpr he)])
  norm_num at h
  linarith only [h,sq_nonneg (scale t-3/10)]

theorem strip_three {ν : Curve 3} (hv : MomentFlow ν) (ht : 0 < t)
    (hm : MinDiffusion (ν 0) (2/5)) : ScaledD ν t ≤ 4 := by
  have hc : PolynomialCost ν (78391/100000) (-441/500) (-9/10) := by
    intro x hx n hr
    obtain ⟨hs,hu⟩ := scale_range hx
    have hp : 0 < 1-scale x := sub_pos.mpr hu
    let A := 2/5 + (1-(2/5))*scale x*(1+(1-scale x)/2)
    have ha : 0 < A := by unfold A; positivity
    have hf : A*scale x ≤ bandClock 3 (2/5) x := by
      rw [bandClock,(clocks_three x).1]
      unfold A scale
      exact le_of_eq (by ring)
    have hh := band_cost hv hx n hr hm ha hf
    rw [(clocks_three x).2] at hh
    have hw := strip_bound_3 hs.le hu.le
    norm_num [order,A] at hh hw ⊢
    exact hh.trans hw
  have h := curve_pass hv ht hc (by
    intro s hs he
    nlinarith [mul_nonneg hs (sub_nonneg.mpr he)])
  norm_num at h
  linarith only [h,sq_nonneg (scale t-49/100)]

#print axioms strip_two
#print axioms strip_three

end
end Landau.Sharp
