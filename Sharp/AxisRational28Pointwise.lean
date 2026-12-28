module
public import Sharp.AxisRational28
public import Sharp.SpeedRoot
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {μ : Measure (Space d)}

namespace Speed

def rationalG (r x : ℝ) :=
  (10*r+12-10*x)/(10*r^2+12*r+3)

def rationalQ (r x : ℝ) :=
  1-r*(2*rationalG r x-(r+x)*(rationalG r x)^2)

theorem rationalG_den_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < 10*r^2+12*r+3 := by positivity

theorem rationalQ_sub_fraction {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    rationalQ r x-x/(x+r) =
      r/(x+r)*(1-(r+x)*rationalG r x)^2 := by
  have hD : 10*r^2+12*r+3 ≠ 0 := ne_of_gt (rationalG_den_pos hr)
  have hxr : x+r ≠ 0 := ne_of_gt (by linarith)
  unfold rationalQ
  field_simp [hD,hxr]
  ring

private theorem root_fraction_variable (L δ t x M : ℝ)
    (hL : 0 < L) (ht : 0 < t) (hδ : 0 ≤ δ)
    (hx0 : 0 < x) (hm : 0 < M)
    (he : (1-M)^2*(δ+L*(t*x)) ≤ M) :
    2*t*((L*x)^2/4*((1-M)^2/M)) ≤
      L*x/2*(x/(x+δ/(L*t))) := by
  have hden : 0 < δ+L*(t*x) := by positivity
  have hscale : 0 < L*t := mul_pos hL ht
  have hfrac : (1-M)^2/M ≤ 1/(δ+L*(t*x)) := by
    have hdiv := div_le_div_of_nonneg_right he (by positivity : 0 ≤ M*(δ+L*(t*x)))
    have hM : M ≠ 0 := ne_of_gt hm
    have hD : δ+L*(t*x) ≠ 0 := ne_of_gt hden
    calc
      (1-M)^2/M = ((1-M)^2*(δ+L*(t*x)))/(M*(δ+L*(t*x))) := by
        field_simp
      _ ≤ M/(M*(δ+L*(t*x))) := hdiv
      _ = 1/(δ+L*(t*x)) := by field_simp
  have hfrac' : (1-M)^2/M ≤ (δ+L*(t*x))⁻¹ := by
    simpa only [one_div] using hfrac
  have htarget : L*t*x/(δ+L*(t*x))=x/(x+δ/(L*t)) := by
    field_simp
    ring
  calc
    2*t*((L*x)^2/4*((1-M)^2/M)) =
        L*x/2*(L*t*x*((1-M)^2/M)) := by ring
    _ ≤ L*x/2*(L*t*x/(δ+L*(t*x))) := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_left hfrac' (by positivity)
      · positivity
    _ = L*x/2*(x/(x+δ/(L*t))) := by rw [htarget]

theorem hot_factor_variable (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ} (ht : 0 < t)
    (i : Fin d) {δ : ℝ} (hδeq : diffusivity μ i=δ) (hδ1 : δ≤1)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    2*t*(clockRootD μ i t x)^2 ≤
      relaxationRate d*x/2*(x/(x+δ/(relaxationRate d*t))) := by
  rcases hx.1.eq_or_lt with hxzero|hxpos
  · simp [← hxzero,clockRootD]
  have hL := relaxationRate_pos hd
  have hM := prescribed_strict hd hs (mul_pos ht hxpos) i
  have hδ0 : 0 ≤ δ := hδeq ▸ hs.diffusivity_nonneg hd i
  have hheat := heat_square hd (mul_pos ht hxpos).le hδ0 hδ1 i hδeq
  rw [clockRootD_square hd hs ht hxpos]
  exact root_fraction_variable (relaxationRate d) δ t x
    (prescribed μ (t*x) i) hL ht hδ0 hxpos hM hheat

theorem hot_factor_rational (hd : 2 ≤ d) (hs : Standard μ) {t : ℝ} (ht : 0 < t)
    (i : Fin d) {δ r : ℝ} (hδeq : diffusivity μ i=δ) (hδ1 : δ≤1)
    (hr : r=δ/(relaxationRate d*t)) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    2*t*(clockRootD μ i t x)^2 ≤
      relaxationRate d*x/2*rationalQ r x := by
  rcases hx.1.eq_or_lt with hxzero|hxpos
  · subst x
    simp [clockRootD,rationalQ]
  have hL := relaxationRate_pos hd
  have hδ0 : 0 ≤ δ := hδeq ▸ hs.diffusivity_nonneg hd i
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hq := rationalQ_sub_fraction hr0 hxpos
  have hbase := hot_factor_variable hd hs ht i hδeq hδ1 x hx
  have hle : x/(x+r) ≤ rationalQ r x := by
    have hnonneg : 0 ≤ r/(x+r)*(1-(r+x)*rationalG r x)^2 := by positivity
    linarith [hq,hnonneg]
  rw [← hr] at hbase
  exact (hbase.trans (mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ relaxationRate d*x/2)))

#print axioms hot_factor_rational

end Speed
end
end Landau.Sharp
