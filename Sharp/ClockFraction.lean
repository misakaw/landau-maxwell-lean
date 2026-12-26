module
public import Sharp.BandCost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem clock_fraction {m δ s x c y : ℝ}
    (hm : m ∈ Set.Icc (0:ℝ) 1) (hd : δ ∈ Set.Ioc (0:ℝ) 1)
    (hs : 0 < s) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hc : c = 9/10 - m/20 + δ*(1-m)/(1+m))
    (he : c*(1+m)*s = δ*x) (hy : 0 < y)
    (hh : y*(1+2*m*s) ≤ 1+m) :
    y*s/(δ+(1-δ)*y*s) ≤ x/(9/10-m/20+x) := by
  have hm0 : 0 ≤ m := hm.1
  have hm1 : m ≤ 1 := hm.2
  have hd0 : 0 < δ := hd.1
  have hd1 : δ ≤ 1 := hd.2
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hdenL : 0 < δ+(1-δ)*y*s := by
    have hys : 0 < y*s := mul_pos hy hs
    have htail : 0 ≤ (1-δ)*y*s :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hd1) hy.le) hs.le
    exact add_pos_of_pos_of_nonneg hd0 htail
  have hdenR : 0 < 9/10-m/20+x := by nlinarith
  have hmden : 1+m ≠ 0 := by linarith
  have hdx : δ*x = ((9/10-m/20)*(1+m)+δ*(1-m))*s := by
    calc
      δ*x = c*(1+m)*s := he.symm
      _ = ((9/10-m/20)*(1+m)+δ*(1-m))*s := by rw [hc]; field_simp [hmden]
  have hdxy : δ*x*y = ((9/10-m/20)*(1+m)+δ*(1-m))*s*y := by
    calc
      δ*x*y = (((9/10-m/20)*(1+m)+δ*(1-m))*s)*y := by rw [hdx]
      _ = ((9/10-m/20)*(1+m)+δ*(1-m))*s*y := by ring
  have hcross :
      x*(δ+(1-δ)*y*s)-y*s*(9/10-m/20+x) =
        δ/(1+m)*(x*((1+m)-y*(1+2*m*s))+y*s*(1-m)*(1-x)) := by
    calc
      x*(δ+(1-δ)*y*s)-y*s*(9/10-m/20+x) =
          δ*x-δ*x*y*s-(9/10-m/20)*y*s := by ring
      _ = c*(1+m)*s-c*(1+m)*s*y*s-(9/10-m/20)*y*s := by rw [he]
      _ = δ/(1+m)*(x*((1+m)-y*(1+2*m*s))+y*s*(1-m)*(1-x)) := by
        rw [hc]
        field_simp [hmden]
        nlinarith [hdx, hdxy]
  have hG₁ : 0 ≤ x*((1+m)-y*(1+2*m*s)) :=
    mul_nonneg hx0 (sub_nonneg.mpr hh)
  have hG₂ : 0 ≤ y*s*(1-m)*(1-x) :=
    mul_nonneg (mul_nonneg (mul_nonneg hy.le hs.le) (sub_nonneg.mpr hm1))
      (sub_nonneg.mpr hx1)
  have hcoef : 0 < δ/(1+m) := div_pos hd0 (by linarith)
  have hcross_nonneg : 0 ≤ x*(δ+(1-δ)*y*s)-y*s*(9/10-m/20+x) := by
    rw [hcross]
    exact mul_nonneg hcoef.le (add_nonneg hG₁ hG₂)
  apply (div_le_div_iff₀ hdenL hdenR).2
  nlinarith [hcross_nonneg]

end
end Landau.Sharp
