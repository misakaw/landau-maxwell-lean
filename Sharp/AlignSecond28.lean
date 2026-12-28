module
public import Sharp.ShiftScale28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {V : Ω → Space d} {K B : ℝ}

theorem rad_bound {x : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    t^2*x ≤ x^3+t^3 := by
  rcases le_total t x with hl|hl
  · have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hl 2) hx
    rw [← pow_succ] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have h := mul_le_mul_of_nonneg_left hl (sq_nonneg t)
  rw [← pow_succ] at h
  exact h.trans (le_add_of_nonneg_left (by positivity))

theorem response_second (ht : 0 < t) (hv : Measurable V)
    (hm : Shift.moment6 ρ V ≤ K*t^3) (hb : ∀ᵐ p ∂ρ, r2 (V p) ≤ B) :
    (∫ p, r2 (V p) ∂ρ) ≤ (K+1)*t := by
  have hr : Measurable (fun p => r2 (V p)) := smooth_r2.continuous.measurable.comp hv
  have hi : Integrable (fun p => r2 (V p)) ρ :=
    Integrable.of_bound hr.aestronglyMeasurable B (hb.mono fun p hp => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (r2_nonneg _)] using hp)
  have hj : Integrable (fun p => r2 (V p)^3) ρ :=
    Integrable.of_bound (hr.pow_const 3).aestronglyMeasurable (B^3) (hb.mono fun p hp => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (r2_nonneg _) _)]
      exact pow_le_pow_left₀ (r2_nonneg _) hp 3)
  have he := integral_mono (hi.const_mul (t^2)) (hj.add (integrable_const (t^3)))
    (fun p => rad_bound (r2_nonneg _) ht)
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add hj (integrable_const _),integral_const,
    probReal_univ,one_smul] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  exact he.trans ((add_le_add_left hm _).trans_eq (by ring))

theorem wide_clock (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1/2)
    {δ : ℝ} (hm : MinDiffusion μ δ) :
    t*δ ≤ bandClock d δ t := by
  have he : t ≤ Landau.Sharp.scale t := by
    unfold Landau.Sharp.scale
    rw [show -2*t = -(2*t) by ring,Real.exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*t))
      (by linarith : 0 ≤ 1-t)]
  refine le_trans ?_ (bandClock_lower hd hm.1 hm.2.1 ht.le)
  refine mul_le_mul he ?_ hm.1 (ht.le.trans he)
  rw [show Real.exp (-2*t) = 1 - Landau.Sharp.scale t by unfold Landau.Sharp.scale; ring]
  nlinarith [mul_nonneg (ht.le.trans he) (sub_nonneg.mpr hm.2.1)]

#print axioms response_second
#print axioms wide_clock

end Align

end
end Landau.Sharp
