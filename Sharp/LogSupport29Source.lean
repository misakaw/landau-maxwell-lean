module
public import Sharp.MovingDensity28
public import Landau.Gap
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LogSupport
variable {d : ℕ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
variable {k i : Fin d} {n m : ℕ} {c h t : ℝ} {x : Space d}
    {μ ν : Measure (Space d)} {f g p u : Space d → ℝ} {F : ℝ → Space d → ℝ}
open Landau.Velocity.LocalLimit
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → Space d}
    {a b W Z : Ω → ℝ} {U : Space d → Space d} {A K : ℝ}

structure Source (μ : Measure (Space d)) (f : Space d → ℝ) : Prop where
  density : Density f
  law : μ = densityMeasure f
  pos : ∀ x, 0 < f x
  finite : Integrable (fun x => Real.log (f x)) μ

theorem Source.integral (h : Source μ f) (p : Space d → ℝ) :
    (∫ x, p x ∂μ) = ∫ x, f x*p x := by
  rw [h.law,h.density.integral_formula]

theorem Source.iff (h : Source μ f) (p : Space d → ℝ) :
    Integrable p μ ↔ Integrable (fun x => f x*p x) := by
  rw [h.law,h.density.integrable_iff]

theorem Source.entropy (h : Source μ f) :
    (∫ x, Real.log (f x) ∂μ) = Moving.H μ := by
  rw [h.integral,Moving.H_eq h.density h.law]
  rfl

theorem pull (hx : MeasurePreserving X P μ) (hp : Integrable p μ) :
    (∫ w, p (X w) ∂P) = ∫ x, p x ∂μ := by
  have hm := hp.aestronglyMeasurable
  rw [← hx.map_eq] at hm ⊢
  exact (integral_map hx.measurable.aemeasurable hm).symm

theorem Source.pull_log (h : Source μ f) (hx : MeasurePreserving X P μ) :
    (∫ w, Real.log (f (X w)) ∂P) = Moving.H μ :=
  (pull hx h.finite).trans h.entropy

theorem Source.ratio (h : Source μ f) (h' : Source ν g) :
    Integrable (fun x => f x/g x) ν ∧
      (∫ x, f x/g x ∂ν) = (∫ _ : Space d, (1:ℝ) ∂μ) := by
  rw [h'.iff,h'.integral,h.integral]
  simp only [mul_div_cancel₀ _ (h'.pos _).ne',mul_one]
  exact ⟨h.density.integrable,trivial⟩

theorem compare [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (h : Source μ f) (h' : Source ν g) (hx : MeasurePreserving X P μ)
    (hy : MeasurePreserving Y P ν) (hw : Integrable W P)
    (he : ∀ᵐ w ∂P, Real.log (f (X w))+W w ≤ Real.log (f (Y w))) :
    Moving.H μ + (∫ w, W w ∂P) ≤ Moving.H ν := by
  obtain ⟨hr,hi⟩ := h.ratio h'
  have hg : Integrable (fun w => Real.log (g (Y w))) P :=
    hy.integrable_comp_of_integrable h'.finite
  have hf : Integrable (fun w => Real.log (f (X w))) P :=
    hx.integrable_comp_of_integrable h.finite
  have hρ : Integrable (fun w => f (Y w)/g (Y w)) P := hy.integrable_comp_of_integrable hr
  have hs : ∀ᵐ w ∂P, Real.log (f (X w)) + W w ≤
      Real.log (g (Y w)) + (f (Y w)/g (Y w) - 1) := by
    filter_upwards [he] with w h₀
    have h₁ := Real.log_le_sub_one_of_pos (div_pos (h.pos (Y w)) (h'.pos (Y w)))
    rw [Real.log_div (h.pos _).ne' (h'.pos _).ne'] at h₁
    exact h₀.trans (by linarith only [h₁])
  have hc := integral_mono_ae (hf.add hw) (hg.add (hρ.sub (integrable_const 1))) hs
  simp only [Pi.add_apply,Pi.sub_apply] at hc
  have hd : Integrable (fun w => f (Y w)/g (Y w)-1) P := hρ.sub (integrable_const 1)
  rw [integral_add hf hw,integral_add hg hd,
    integral_sub hρ (integrable_const 1),h.pull_log hx,h'.pull_log hy,pull hy hr,hi] at hc
  simpa using hc

#print axioms compare

end LogSupport
end
end Landau.Sharp
