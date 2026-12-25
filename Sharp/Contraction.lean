module
public import Sharp.Entropy
public import Landau.BrownianRealization
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

/-- Markov contraction for bounded changes of initial weights, on a product
space with a common source of randomness. -/
theorem path_pair {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {w : Space d → ℝ}
    (hw : Measurable w) (hb : ∀ x, w x ∈ Icc (0:ℝ) 2)
    {F : Ω × Space d → Space d} (hF : Measurable F)
    {f : Space d → ℝ} (hf : Measurable f) (hu : ∀ x, |f x| ≤ 1) :
    |(∫ x, f x ∂(P.prod (μ.withDensity (fun x => ENNReal.ofReal (w x)))).map F) -
      ∫ x, f x ∂(P.prod μ).map F| ≤ ∫ x, |w x-1| ∂μ := by
  have he := prod_withDensity (μ := P) (ν := μ)
    (measurable_const (a := (1:ℝ≥0∞))) hw.ennreal_ofReal
  simp only [withDensity_const,one_smul,one_mul] at he
  rw [he,integral_map hF.aemeasurable hf.aestronglyMeasurable,
    integral_map hF.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun z : Ω × Space d => ENNReal.ofReal (w z.2))
      (hw.ennreal_ofReal.comp measurable_snd) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [fun x => ENNReal.toReal_ofReal (hb x).1,smul_eq_mul]
  have hG : Integrable (fun z => f (F z)) (P.prod μ) :=
    (integrable_const (1:ℝ)).mono' (hf.comp hF).aestronglyMeasurable
      (ae_of_all _ (fun z => by rw [Real.norm_eq_abs];exact hu _))
  have hW : Integrable (fun z => w z.2*f (F z)) (P.prod μ) :=
    (integrable_const (2:ℝ)).mono' ((hw.comp measurable_snd).mul (hf.comp hF)).aestronglyMeasurable
      (ae_of_all _ (fun z => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb z.2).1]
        exact (mul_le_of_le_one_right (hb z.2).1 (hu _)).trans (hb z.2).2))
  have hA : Integrable (fun z => |w z.2-1|) (P.prod μ) :=
    (integrable_const (1:ℝ)).mono'
      (continuous_abs.measurable.comp ((hw.comp measurable_snd).sub (measurable_const (a := (1:ℝ))))).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_abs,abs_le]
        constructor <;> linarith [(hb z.2).1,(hb z.2).2])
  rw [← integral_sub hW hG,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hA (ae_of_all _ fun z => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs,← sub_one_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu _)
  rw [integral_prod_symm _ hA]
  simp

theorem sign_test {P Q : Measure (Space d)} {c : ℝ}
    (hp : Density (canonicalDensity P)) (hq : Density (canonicalDensity Q))
    (hep : P = densityMeasure (canonicalDensity P))
    (heq : Q = densityMeasure (canonicalDensity Q))
    (test : ∀ f : Space d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      |(∫ x, f x ∂P) - ∫ x, f x ∂Q| ≤ c) :
    (∫ x, |canonicalDensity P x-canonicalDensity Q x|) ≤ c := by
  let f (x : Space d) := if canonicalDensity Q x ≤ canonicalDensity P x then (1:ℝ) else -1
  have hm : Measurable f := Measurable.ite
    (measurableSet_le (Q.measurable_rnDeriv volume).ennreal_toReal
      (P.measurable_rnDeriv volume).ennreal_toReal) measurable_const measurable_const
  have hu (x) : |f x| ≤ 1 := by unfold f; split <;> norm_num
  have hi {g : Space d → ℝ} (hg : Density g) : Integrable (fun x => g x*f x) :=
    hg.integrable.mono' (hg.integrable.aestronglyMeasurable.mul hm.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hg.nonneg x)]
        exact mul_le_of_le_one_right (hg.nonneg x) (hu _))
  have h := (le_abs_self _).trans (test f hm hu)
  rw [hep,heq,hp.integral_formula,hq.integral_formula,← integral_sub (hi hp) (hi hq)] at h
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) h
  dsimp only [f]
  split
  · rename_i hh
    rw [abs_of_nonneg (sub_nonneg.mpr hh),mul_one,mul_one]
  · rename_i hh
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hh))]
    ring

/-- Equal initial diagonal diffusivities give literally the same random map.
This uses a principal frame and keeps the common driving noise unchanged. -/
theorem identical_velocity [NeZero d] (E : Experiment d) {ρ : Measure (Space d)}
    (h : diffusivity ρ = diffusivity μ) : E.velocity ρ = E.velocity μ := by
  have hp : prescribed ρ = prescribed μ := by
    funext τ i
    rw [prescribed,prescribed,h]
  have hs : physical ρ = physical μ := by
    unfold physical
    congr 1
  unfold Experiment.velocity
  congr 1

theorem density_contraction (hd : 2 ≤ d) (hx : MomentFlow ξ) (hv : MomentFlow ν)
    {w : Space d → ℝ}
    (hw : Measurable w) (hb : ∀ x, w x ∈ Icc (0:ℝ) 2)
    (he : ξ 0 = (ν 0).withDensity (fun x => ENNReal.ofReal (w x)))
    (hm : diffusivity (ξ 0) = diffusivity (ν 0)) (ht : 0 < t) :
    (∫ x, |canonicalDensity (ξ t) x-canonicalDensity (ν t) x|) ≤ ∫ x, |w x-1| ∂ν 0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,_⟩ := universal_realization hd
  obtain ⟨hp,hep⟩ := hx.canonical (static_estimate hd) ht
  obtain ⟨hq,heq⟩ := hv.canonical (static_estimate hd) ht
  apply sign_test hp hq hep heq
  intro f hf hu
  have := (hx.normal 0 le_rfl).prob
  have := (hv.normal 0 le_rfl).prob
  obtain ⟨hx',hx0⟩ := E.velocity_solution (hx.normal 0 le_rfl) hd
  obtain ⟨hv',hv0⟩ := E.velocity_solution (hv.normal 0 le_rfl) hd
  rw [hx.unique hx' hx0.symm ht.le,hv.unique hv' hv0.symm ht.le,
    Experiment.pathLaw,Experiment.pathLaw,identical_velocity E hm,he]
  exact path_pair E.P hw hb (E.flow_meas _ t) hf hu

#print axioms path_pair
#print axioms sign_test
#print axioms density_contraction
end
end Landau.Sharp
