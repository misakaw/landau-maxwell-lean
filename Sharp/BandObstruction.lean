module
public import Sharp.ClockCeiling
public import Sharp.RampEarly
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


/-- The common directional clock has a uniform small-time obstruction.
The conclusion concerns the majorant in band_cost, not the physical sliceCost. -/
theorem band_obstruction (hd : 2 ≤ d) (ht : 0 < t)
    (hs : scale t ≤ 1/20) (hz : 0 ≤ δ) (hm : δ ≤ rampWidth d t)
    (ha : 0 < a) (hf : a * scale t ≤ bandClock d δ t) :
    1+1/(d:ℝ) < heatRatio d t *
      ((3+1/(2*order d))*scale t/a - 5/2*scale t^2) := by
  let q := order d
  let n := (d:ℝ)/q
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1 ≤ q := by unfold q order; linarith
  have hp : 0 < q := by linarith
  have hn : 0 < n := by unfold n; positivity
  have hn' : n ≤ 2 := by unfold n; field_simp; unfold q order; linarith
  have hss := (scale_range ht).1
  have hb : a ≤ 2*n*scale t := by
    apply le_of_mul_le_mul_right _ hss
    have hl : 0 ≤ fisherClock d t := (sq_nonneg _).trans (fisherClock_lower hd ht.le)
    have hh : fisherClock d t ≤ n*scale t^2 := clock_ceiling hd ht.le
    change δ ≤ n*scale t at hm
    change a*scale t ≤ (1-δ)*fisherClock d t+δ*scale t at hf
    linarith only [hf,hh,mul_nonneg hz hl,mul_le_mul_of_nonneg_right hm hss.le]
  have hj : 1/(2*n) ≤ scale t/a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith only [hb]
  have hT : (1-scale t)^2 ≤ thermalFactor d t * Real.exp (2*t)^2 := by
    have hR : relaxationRate d ≤ 8 := by
      change 4*(d:ℝ)/q ≤ 8
      unfold n at hn'
      rw [mul_div_assoc]
      linarith
    unfold thermalFactor scale
    rw [sub_sub_cancel,← Real.exp_natCast_mul,← Real.exp_natCast_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hR ht.le]

  have hy : 9/10 ≤ thermalFactor d t * Real.exp (2*t)^2 := by nlinarith
  have hs' : scale t^2 ≤ 1/400 := by nlinarith
  have hi : 1/(4*q) ≤ 1/4 := by field_simp; linarith
  have hd₀ : (0:ℝ) < d := by linarith
  have hc : 1/(d:ℝ) ≤ 1/4+1/(4*q) := by
    field_simp
    unfold q order
    nlinarith [sq_nonneg ((d:ℝ)-2)]
  let Z := n*((3+1/(2*q))*scale t/a - 5/2*scale t^2)
  have hZ : 3/2+1/(4*q)-1/80 ≤ Z := by
    have hw := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ n*(3+1/(2*q)))
    rw [show n*(3+1/(2*q))*(1/(2*n)) = 3/2+1/(4*q) by field_simp; ring] at hw
    unfold Z
    rw [mul_div_assoc]
    linarith only [hw,hs',mul_le_mul_of_nonneg_right hn' (sq_nonneg (scale t))]
  have hZ' : 0 ≤ Z := by linarith [show 0 ≤ 1/(4*q) by positivity]
  have hh := mul_le_mul_of_nonneg_right hy hZ'
  change 1+1/(d:ℝ) < n * (thermalFactor d t * Real.exp (2*t)^2) *
      ((3+1/(2*q))*scale t/a - 5/2*scale t^2)
  rw [mul_comm n, mul_assoc]
  change 1+1/(d:ℝ) < thermalFactor d t * Real.exp (2*t)^2 * Z
  linarith only [hh,hZ,hi,hc]

#print axioms band_obstruction

end
end Landau.Sharp
