module
public import Sharp.Scores
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

/-- Disintegration of an expectation against independent Gaussian noise.
The label can be an arbitrary random variable in a larger space. -/
theorem weighted_observation (hy : Measurable Y) (r : ℝ) (hs : 0 < s)
    {F : Ω → ℝ} {G : Space d → ℝ}
    (h : Mean (P.prod (densityMeasure (gauss (d := d) s))) a
      (fun z => F z.1 * G (z.2 + r • Y z.1))) :
    Mean volume a (fun x => (∫ ω, kernel r s x (Y ω) * F ω ∂P) * G x) := by
  have hm : Measurable (gauss (d := d) s) := (smooth_gauss _).continuous.measurable
  have he := prod_withDensity (μ := P) (ν := (volume : Measure (Space d)))
    (measurable_const (a := (1:ℝ≥0∞))) hm.ennreal_ofReal
  simp only [withDensity_const,one_smul,one_mul] at he
  rw [densityMeasure,he] at h
  have hw : Measurable (fun z : Ω × Space d => ENNReal.ofReal (gauss s z.2)) :=
    hm.ennreal_ofReal.comp measurable_snd
  have ht : ∀ᵐ z ∂(P.prod (volume : Measure (Space d))),
      ENNReal.ofReal (gauss s z.2) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' hw ht).mp h.integrable
  have hv := h.value
  rw [integral_withDensity_eq_integral_toReal_smul hw ht] at hv
  simp only [smul_eq_mul,fun x : Space d => ENNReal.toReal_ofReal (gauss_pos x hs).le] at hi hv
  have hf : Mean (P.prod volume) a
      (fun z => gauss s z.2 * (F z.1 * G (z.2 + r • Y z.1))) := ⟨hi,hv⟩
  have hp : MeasurePreserving (fun p : Ω × Space d => (p.1,p.2-r • Y p.1))
      (P.prod volume) (P.prod volume) :=
    (MeasurePreserving.id P).skew_product (g := fun y x => x-r • Y y)
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun y => (measurePreserving_sub_right volume (r • Y y)).map_eq)
  refine (hf.preserving hp).marginal.congr fun x => ?_
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun ω => by
    simp only [sub_add_cancel,kernel,mul_assoc])

end
end Landau.Sharp
