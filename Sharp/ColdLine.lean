module
public import Sharp.CovCost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


theorem cold_slope {D R f u : ℝ} (hd : 2 ≤ D) (hr : 0 ≤ R) (hr' : R < 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hb : R ≤ u^2) (hf : 0 < f)
    (h : f ≤ (1-u)*(1-R)) :
    (3-R/2)/(1-R)^2 ≤ ((3*D-5/2)/f+5/2/(1-R))/D := by
  have hp : 0 < D := by linarith
  have ha := sub_pos.mpr hr'
  have h₀ := hu.1
  have hw : 2*R*(1-u) ≤ u*(1-R) := by
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ 2-u by linarith [hu.2]),
      mul_nonneg h₀ (sq_nonneg (1-u))]
  have h₁' : 2*R*f ≤ u*(1-R)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_right hw ha.le]
  have h₂ : u*(1-R)^2 ≤ ((1-R)-f)*(1-R) := by
    linarith only [mul_le_mul_of_nonneg_right h ha.le]
  have h₃ : 5/4*D ≤ 3*D-5/2 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₃ (mul_nonneg
    (by linarith only [h,mul_nonneg h₀ ha.le] : 0 ≤ 1-R-f) ha.le),
    mul_le_mul_of_nonneg_left (h₁'.trans h₂) hp.le]

theorem cold_line {D R f T I : ℝ} (hd : 2 ≤ D) (hr : 0 ≤ R) (hr' : R < 1)
    (hf : 0 < f) (hu : f ≤ 1-R)
    (hs : (3-R/2)/(1-R)^2 ≤ ((3*D-5/2)/f+5/2/(1-R))/D)
    (ht : 0 ≤ T) (ht' : T ≤ D) (hi : 1/(1-R+R*T) ≤ I) (hj : f*I ≤ 1) :
    (3*T-5/2)*I ≤ T*(((3*D-5/2)/f+5/2/(1-R))/D)-5/2/(1-R) := by
  have hp : 0 < D := by linarith
  have ha := sub_pos.mpr hr'
  rcases le_total (3*T-5/2) 0 with h|h
  · refine (mul_le_mul_of_nonpos_left hi h).trans ?_
    apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_left hs ht) (le_refl _))
    have hx : 0 < 1-R+R*T := by positivity
    field_simp
    linarith only [mul_nonneg (by linarith : 0 ≤ 3-R/2) (mul_nonneg hr (sq_nonneg T))]
  have hI : I ≤ 1/f := (le_div_iff₀ hf).mpr (by rwa [mul_comm])
  apply (mul_le_mul_of_nonneg_left hI h).trans
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hu)]

end
end Landau.Sharp
