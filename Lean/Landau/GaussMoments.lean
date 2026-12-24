module

public import Landau.GaussSmooth
public import Landau.SourceIntegral
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

/-! Gaussian moments and a Fubini formula for translated kernels. -/

namespace Landau.Velocity
open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

section
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {a b : ℝ} {f g : Ω → ℝ} {k : Ξ → ℝ}

theorem Mean.congr (h : Mean μ a f) (he : ∀ x, f x = g x) : Mean μ a g :=
  (funext he : f = g) ▸ h

theorem Mean.product [SFinite μ] [SFinite ν] (h : Mean μ a f) (h' : Mean ν b k) :
    Mean (μ.prod ν) (a*b) (fun z => f z.1 * k z.2) := by
  have hi := h.integrable.mul_prod h'.integrable
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul,h'.value,integral_mul_const,h.value]

theorem Mean.marginal [SFinite μ] [SFinite ν] {F : Ω × Ξ → ℝ}
    (h : Mean (μ.prod ν) a F) :
    Mean ν a (fun x => ∫ y, F (y,x) ∂μ) :=
  ⟨h.integrable.integral_prod_right,(integral_prod_symm _ h.integrable).symm.trans h.value⟩

theorem Mean.preserving {T : Ξ → Ω} (h : Mean μ a f) (ht : MeasurePreserving T ν μ) :
    Mean ν a (fun x => f (T x)) := by
  refine ⟨(ht.integrable_comp h.integrable.aestronglyMeasurable).mpr h.integrable,?_⟩
  rw [← integral_map ht.measurable.aemeasurable (by
    rw [ht.map_eq]
    exact h.integrable.aestronglyMeasurable),ht.map_eq,h.value]

end

variable {d : ℕ} (i j : Fin d) {s : ℝ} {μ : Measure (Space d)}
  {f g : Space d → ℝ} {a b : ℝ}

theorem mean_gauss (d : ℕ) (hs : 0 < s) : Mean volume 1 (gauss (d := d) s) :=
  ⟨integrable_gauss d hs,integral_gauss d hs⟩

theorem GaussTerm.mean_D (h : GaussTerm f) : Mean volume 0 (D i f) :=
  ⟨(h.partialD i).integrable,(vanish_D i h.smooth h.integrable).integral_zero
    (h.partialD i).integrable⟩

theorem mean_gauss_coord (hs : 0 < s) :
    Mean volume 0 (fun x : Space d => x i * gauss s x) := by
  have h := ((GaussTerm.normal hs).mean_D i).scale (-s)
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  rw [D_gauss]
  field_simp

theorem mean_gauss_pair (hs : 0 < s) :
    Mean volume (if i = j then s else 0) (fun x : Space d => x i * x j * gauss s x) := by
  let c : ℝ := if i = j then 1 else 0
  have h := (((mean_gauss d hs).scale c).sub (((GaussTerm.normal hs).coord j).mean_D i)).scale s
  have hv : s*(c*1-0) = if i = j then s else 0 := by simp [c]
  refine (h.change_value hv).congr fun x => ?_
  rw [D_mul i x (by fun_prop) (smooth_gauss _),D_coord,D_gauss]
  unfold c
  field_simp
  ring

theorem shift_preserving (μ : Measure (Space d)) [SFinite μ] (r : ℝ) :
    MeasurePreserving (fun p : Space d × Space d => (p.1,p.2-r • p.1))
      (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).skew_product (g := fun y x => x-r • y)
    (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun y => (measurePreserving_sub_right volume (r • y)).map_eq)

theorem Mean.shift [SFinite μ] (h : Mean μ a f) (hg : Mean volume b g) (r : ℝ) :
    Mean (μ.prod volume) (a*b) (fun p => f p.1*g (p.2-r • p.1)) :=
  (h.product hg).preserving (shift_preserving μ r)

theorem mean_mix (μ : Measure (Space d)) [IsProbabilityMeasure μ] (r : ℝ) (hs : 0 < s) :
    Mean volume 1 (mix μ r s) := by
  have h := ((Mean.const (μ := μ) 1).shift (mean_gauss d hs) r).marginal
  simp only [one_mul] at h
  exact h

def logMix (μ : Measure (Space d)) (r s : ℝ) (x : Space d) := Real.log (mix μ r s x)

variable (μ) [IsProbabilityMeasure μ] (r : ℝ)

theorem smooth_logMix (hs : 0 < s) : ContDiff ℝ ∞ (logMix μ r s) :=
  (smooth_mix r μ hs).log (fun x => (mix_pos x r μ hs).ne')

theorem exp_logMix (hs : 0 < s) (x : Space d) : Real.exp (logMix μ r s x) = mix μ r s x :=
  Real.exp_log (mix_pos x r μ hs)

theorem prob_logMix (hs : 0 < s) : IsProbabilityMeasure (law (logMix μ r s)) := by
  constructor
  unfold law
  simp_rw [exp_logMix μ r hs]
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (mean_mix μ r hs).integrable
      (ae_of_all _ fun x => (mix_pos x r μ hs).le),(mean_mix μ r hs).value,ENNReal.ofReal_one]

theorem mean_logMix (hs : 0 < s)
    (h : Mean (μ.prod volume) a (fun p => f p.2 * kernel r s p.2 p.1)) :
    Mean (law (logMix μ r s)) a f := by
  have h₀ : Mean volume a (fun x => Real.exp (logMix μ r s x)*f x) := by
    refine h.marginal.congr fun x => ?_
    change (∫ y, f x * kernel r s x y ∂μ) = _
    rw [integral_const_mul,exp_logMix μ r hs,mul_comm]
    rfl
  exact ⟨(law_integrable (smooth_logMix μ r hs)).mpr h₀.integrable,
    (law_integral (smooth_logMix μ r hs) f).trans h₀.value⟩

end
end Landau.Velocity
