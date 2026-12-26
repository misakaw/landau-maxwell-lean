module
public import Sharp.VarianceCold
public import Sharp.CovDecay
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem cv_variance {d : ℕ} {ν : Curve d} {t m z C : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t)) (he : m = 1/order d)
    (hz : z*order d^2 ≤ ∑ i, (sourceTemperature ν n i - 1)^2)
    (hc : ∀ i, scale t^2*info (flowLog ν (regR n) (regS n) t) i ≤ C) :
    sliceCost ν n t ≤ heatRatio d t*((3+m/2)*C - 5/2*scale t^2)
      - 5/2*scale t^2*(1-scale t)^2*z*(heatRatio d t/(1+m))^2 := by
  have hd := hv.dim
  have hq := order_pos hd
  have hdp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp := thermalFactor_pos d t
  let y := heatRatio d t
  let R := thermalFactor d t
  let s := scale t
  let q := order d
  have hy : 0 ≤ y := (heatRatio_pos hd _).le
  obtain ⟨hT,htr,hi,_⟩ := physical_signed_source hd hv ht.le n hr
  have hk : 0 ≤ y*s^2 := by positivity
  have hh : ∀ i, y*s^2 * info (flowLog ν (regR n) (regS n) t) i ≤ y*C := by
    intro i
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc i) hy
  have hn : (d:ℝ)/q=1+m := by rw [he];unfold q;field_simp;unfold order;ring
  have hcoeff : 3*(d:ℝ)-5/2 = q*(3+m/2) := by
    rw [he]
    unfold q
    field_simp
    unfold order
    ring
  have hfactor : R = (1-s)^2*(y/(1+m)) := by
    have hu : 1-s = Real.exp (-2*t) := by unfold s scale;ring
    rw [hu,← hn]
    have hy' : y = (d:ℝ)/q*(R*Real.exp (2*t)^2) := rfl
    rw [hy',mul_div_cancel_left₀ _ (by unfold q;positivity : (d:ℝ)/q ≠ 0),
      neg_mul,Real.exp_neg]
    have hne := (Real.exp_pos (2*t)).ne'
    field_simp
  apply le_of_mul_le_mul_left _ hq
  apply (signed_load hv ht n hr).trans
  apply (variance_cold hd hT htr hp.le (thermal_strict hd ht) hi hk hh).trans
  have hw : q+R*(z*q^2/(d:ℝ)) ≤
      q+R*((∑ i, (sourceTemperature ν n i - 1)^2)/(d:ℝ)) :=
    add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz hdp.le) hp.le)
  apply (sub_le_sub_left (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 5/2*(y*s^2) by positivity)) _).trans
  rw [hcoeff, hfactor]
  change q*(3+m/2)*(y*C)-5/2*(y*s^2)*(q+(1-s)^2*(y/(1+m))*(z*q^2/(d:ℝ))) ≤
    q*(y*((3+m/2)*C-5/2*s^2)-5/2*s^2*(1-s)^2*z*(y/(1+m))^2)
  have h₁ : 0 < q := hq
  have hh' : (d:ℝ) = (1+m)*q := (div_eq_iff h₁.ne').mp hn
  have hm : 0 < 1+m := by rw [← hn];positivity
  rw [hh']
  exact le_of_eq (by field_simp; ring)

end
end Landau.Sharp
