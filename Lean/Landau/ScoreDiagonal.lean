module

public import Landau.ScoreCross

@[expose] public section

/-! Fubini, polarization and the two-particle integral for a score field. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}


def collisionProduction (μ : Measure (Space d)) (p : VectorField d) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((1/2) * tensorForm (x-y) (p x-p y)) ∂μ ∂μ

namespace ScoreIdentities
variable {p : VectorField d} {a : Channel d → ℝ}

theorem diagonal_mean (h : ScoreIdentities μ p) (hs : Standard μ) (hd : 2 ≤ d)
    (ha : ∀ c, Mean μ (a c) (fun x => fieldComponent p c x ^ 2)) :
    Mean (μ.prod μ) (∑ c, weights (diffusivity μ) (order d) c * a c)
      (fun z => tensorForm (z.1-z.2) (p z.1)) := by
  let _ := hs.prob
  have hu := Mean.univ fun c => (ha c).scale (weights (diffusivity μ) (order d) c)
  have hv (x : Space d) := hs.mean_tensorForm x (p x)
  have hp (i : Fin d) : AEMeasurable (fun z : Space d × Space d => p z.1 i) (μ.prod μ) :=
    (h.zero i).integrable.aemeasurable.comp_fst
  have hm : AEMeasurable (fun z : Space d × Space d => tensorForm (z.1-z.2) (p z.1))
      (μ.prod μ) := by
    unfold tensorForm
    apply Finset.aemeasurable_fun_sum
    intro i _
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (show Continuous (fun z : Space d × Space d => tensor (z.1-z.2) i j) by
      unfold tensor r2
      by_cases hij : i = j <;> simp only [hij,ite_true,ite_false] <;> fun_prop).aemeasurable.mul ((hp i).mul (hp j))
  have hi : Integrable (fun z : Space d × Space d => tensorForm (z.1-z.2) (p z.1))
      (μ.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (hv x).integrable,?_⟩
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (tensorForm_nonneg _ _ hd),fun x => (hv x).value]
    exact hu.integrable
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [fun x => (hv x).value]
  exact hu.value

theorem mean (h : ScoreIdentities μ p) (hs : Standard μ) (hd : 2 ≤ d)
    (ha : ∀ c, Mean μ (a c) (fun x => fieldComponent p c x ^ 2)) :
    Mean (μ.prod μ) ((∑ c, weights (diffusivity μ) (order d) c * a c) - d)
      (fun z => (1/2) * tensorForm (z.1-z.2) (p z.1 - p z.2)) := by
  let _ := hs.prob
  have hu := h.diagonal_mean hs hd ha
  have hv := hu.preserving Measure.measurePreserving_swap
  have hw := ((hu.add hv).sub ((h.cross hs hd).scale 2)).scale (1/2)
  refine (hw.change_value (by ring)).congr ?_
  intro z
  simp only [Prod.fst_swap,Prod.snd_swap,tensor_difference,neg_sub]

theorem collision_eq (h : ScoreIdentities μ p) (hs : Standard μ) (hd : 2 ≤ d)
    (ha : ∀ c, Mean μ (a c) (fun x => fieldComponent p c x ^ 2)) :
    collisionProduction μ p =
      ENNReal.ofReal ((∑ c, weights (diffusivity μ) (order d) c * a c) - d) := by
  let _ := hs.prob
  have hu := h.mean hs hd ha
  rw [← hu.value,ofReal_integral_eq_lintegral_ofReal hu.integrable
    (ae_of_all _ fun _ => mul_nonneg (by norm_num) (tensorForm_nonneg _ _ hd)),
    lintegral_prod _ hu.integrable.aemeasurable.ennreal_ofReal]
  rfl

end ScoreIdentities


end
end Landau.Velocity
