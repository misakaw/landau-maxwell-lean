module
public import Sharp.BrownianPsi
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


def relCell (f g : ℝ → ℝ) (x : ℝ) := f x * Real.log (f x) - f x * Real.log (g x)

variable {P : Measure ℝ} {f g : ℝ → ℝ}

theorem rel_cell_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hi : Integrable f P) (hj : Integrable g P) (hk : Integrable (relCell f g) P)
    (he : (∫ x, f x ∂P) = a) (hd : (∫ x, g x ∂P) = b) :
    a * Real.log a - a * Real.log b ≤ ∫ x, relCell f g x ∂P := by
  have hl := hi.mul_const (Real.log a - Real.log b)
  have hr := ((hj.const_mul a).div_const b)
  have hh := integral_mono hl ((hk.add hr).sub hi) (fun x => by
    simp only [Pi.sub_apply, Pi.add_apply,relCell]
    linarith only [cell_gibbs (hf x) ha (hg x) hb])
  rw [integral_sub' (hk.add hr) hi, integral_add' hk hr, integral_div,
    integral_const_mul,integral_mul_const,he,hd,mul_div_cancel_right₀ _ hb.ne'] at hh
  linarith only [hh]

theorem shifted_integrable_ae (P : Measure ℝ) [IsProbabilityMeasure P]
    (hf : Measurable f) (hi : Integrable f volume) :
    ∀ᵐ z : ℝ, Integrable (fun x => f (z-x)) P := by
  have hm : Measurable (fun p : ℝ × ℝ => f (p.1-p.2)) := hf.comp (by fun_prop)
  have h : Integrable (fun p : ℝ × ℝ => f (p.1-p.2)) (volume.prod P) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    constructor
    · filter_upwards with x
      exact (measurePreserving_sub_right volume x).integrable_comp_of_integrable hi
    · simp_rw [integral_sub_right_eq_self (fun x => ‖f x‖)]
      exact integrable_const _
  exact h.prod_right_ae

theorem relative_shift {F G : ℝ → ℝ} (P : Measure ℝ) [IsProbabilityMeasure P]
    (hf : Measurable f) (hg : Measurable g) (ha : ∀ x, 0 < f x) (hb : ∀ x, 0 < g x)
    (hi : Integrable f volume) (hj : Integrable g volume)
    (hk : Integrable (relCell f g) volume) (hl : Integrable (relCell F G) volume)
    (hF : ∀ x, 0 < F x) (hG : ∀ x, 0 < G x)
    (he : shiftNoise P f =ᵐ[volume] F) (hd : shiftNoise P g =ᵐ[volume] G) :
    (∫ x, relCell F G x) ≤ ∫ x, relCell f g x := by
  have hm : Measurable (relCell f g) :=
    (hf.mul hf.log).sub (hf.mul hg.log)
  have hh := shift_average P _ hm hk
  rw [← hh.2]
  apply integral_mono_ae hl hh.1
  filter_upwards [shifted_integrable_ae P hf hi,shifted_integrable_ae P hg hj,
    shifted_integrable_ae P hm hk,he,hd] with x hx hy hz hx' hy'
  exact rel_cell_mean (hF x) (hG x) (fun y => ha (x-y)) (fun y => hb (x-y))
    hx hy hz hx' hy'

end
end Landau.Sharp
