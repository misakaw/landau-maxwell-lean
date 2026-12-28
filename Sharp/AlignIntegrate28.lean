module
public import Sharp.AlignContinuous28
public import Sharp.ShiftDilation28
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

variable [NeZero d]

theorem Comparison.integrable {ρ : Measure (Space d)} [IsFiniteMeasure ρ]
    (hc : Comparison d) (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 < t) {F : Space d → Space d} (hf : Measurable F)
    (hi : Integrable (fun x => r2 (F x)) ρ) :
    Integrable (fun x => kernelEntropy μ t (F x)) ρ := by
  have hm : AEStronglyMeasurable (kernelEntropy μ t ∘ F) ρ :=
    ((hc.cont E hd hs ht).measurable.comp hf).aestronglyMeasurable
  have h := (((hi.div_const (bandClock d 0 t)).const_mul ((d:ℝ)+1)).add
    (integrable_const (d:ℝ))).add (integrable_const |kernelEntropy μ t 0|)
  refine h.mono' hm ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  have he := hc.osc E hd hs ht (F x) 0
  rw [sub_zero,abs_sub_comm] at he
  have hpos := div_nonneg (r2_nonneg (F x)) (bandClock_pos_of_pos hd le_rfl zero_le_one ht).le
  have ha := abs_sub_le (kernelEntropy μ t (F x)) (kernelEntropy μ t 0) 0
  rw [sub_zero,sub_zero] at ha
  exact ha.trans (add_le_add_left (he.trans (price_growth d hpos)) _)

omit [NeZero d] in
theorem label_integrable {ρ : Measure (Space d)} (hρ : SecondMoments ρ) (j : Fin d) (s : ℝ) :
    Integrable (fun x => r2 (x j • e j + s • Shift.off j x)) ρ := by
  have hl := (hρ.velocity j).integrable_sq
  have hr : Integrable (fun x => r2 (Shift.off j x)) ρ := by
    simp only [Shift.off_sq]
    exact hρ.total.1.sub hl
  have ht := (hl.add (hr.const_mul (s^2))).const_mul 2
  have hF : Continuous (fun x : Space d => r2 (x j • e j + s • Shift.off j x)) := by
    exact smooth_r2.continuous.comp (by unfold Shift.off; fun_prop)
  refine ht.mono' hF.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (r2_nonneg _)]
  have hb := r2_triangle (x j • e j) (s • Shift.off j x)
  rw [r2_smul,r2_smul,basis_r2,mul_one] at hb
  exact hb

theorem Comparison.dilation_integrable {ρ : Measure (Space d)} [IsFiniteMeasure ρ]
    (hc : Comparison d) (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 < t) (hρ : SecondMoments ρ) (j : Fin d) (s : ℝ) :
    Integrable (fun x => Shift.dilation μ j t x s) ρ :=
  hc.integrable E hd hs ht (F := fun x => x j • e j + s • Shift.off j x)
    (by unfold Shift.off; fun_prop) (label_integrable hρ j s)

theorem Comparison.dilation_meas (hc : Comparison d) (E : Experiment d) (hd : 2 ≤ d)
    (hs : Standard μ) (ht : 0 < t) (j : Fin d) (s : ℝ) :
    Measurable (fun x => Shift.dilation μ j t x s) :=
  (hc.cont E hd hs ht).measurable.comp (f := fun x => x j • e j + s • Shift.off j x)
    (by unfold Shift.off; fun_prop)

#print axioms Comparison.dilation_integrable

end Align

end
end Landau.Sharp
