module

public import Landau.Paper

@[expose] public section

namespace Landau.Velocity.ArticleFlow
open MeasureTheory
open Landau.Angular
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {μ : Measure (Space d)}

/-- A velocity-side L² bound makes the Lebesgue-by-measure collision cost finite. -/
theorem finite_cost [IsFiniteMeasure μ] (hd : 2 ≤ d) (hm : SecondMoments μ)
    {G : VectorField d}
    (hG : ∀ c, MemLp (fieldComponent G c) 2 volume) :
    gradientCost μ G ≠ ⊤ := by
  have hskew (i j : Fin d) :
      MemLp (fun z : Space d × Space d =>
        skewField (z.1-z.2) (G z.1) i j) 2 (volume.prod μ) := by
    have hbase : MemLp
        (fun z : Space d × Space d => fieldComponent G (.inr (i,j)) z.1)
        2 (volume.prod μ) := (hG (.inr (i,j))).comp_fst μ
    have hcross₁ : MemLp
        (fun z : Space d × Space d => (G z.1) j * z.2 i) 2 (volume.prod μ) := by
      have hYi : AEStronglyMeasurable
          (fun z : Space d × Space d => z.2 i) (volume.prod μ) := by
        exact (by fun_prop : Continuous (fun z : Space d × Space d => z.2 i)).aestronglyMeasurable
      have hmeas : AEStronglyMeasurable
          (fun z : Space d × Space d => (G z.1) j * z.2 i) (volume.prod μ) :=
        ((hG (.inl j)).comp_fst μ).aestronglyMeasurable.mul
          hYi
      apply (memLp_two_iff_integrable_sq hmeas).2
      simpa [fieldComponent, channelField, mul_pow] using
        (hG (.inl j)).integrable_sq.mul_prod (hm.velocity i).integrable_sq
    have hcross₂ : MemLp
        (fun z : Space d × Space d => (G z.1) i * z.2 j) 2 (volume.prod μ) := by
      have hYj : AEStronglyMeasurable
          (fun z : Space d × Space d => z.2 j) (volume.prod μ) := by
        exact (by fun_prop : Continuous (fun z : Space d × Space d => z.2 j)).aestronglyMeasurable
      have hmeas : AEStronglyMeasurable
          (fun z : Space d × Space d => (G z.1) i * z.2 j) (volume.prod μ) :=
        ((hG (.inl i)).comp_fst μ).aestronglyMeasurable.mul
          hYj
      apply (memLp_two_iff_integrable_sq hmeas).2
      simpa [fieldComponent, channelField, mul_pow] using
        (hG (.inl i)).integrable_sq.mul_prod (hm.velocity j).integrable_sq
    have heq : (fun z : Space d × Space d =>
        skewField (z.1-z.2) (G z.1) i j) =
        fun z => fieldComponent G (.inr (i,j)) z.1 - (G z.1) j * z.2 i +
          (G z.1) i * z.2 j := by
      funext z
      simp only [fieldComponent, channelField]
      unfold skewField
      simp only [Pi.sub_apply]
      ring
    rw [heq]
    exact (hbase.sub hcross₁).add hcross₂
  have hsq (i j : Fin d) : Integrable
      (fun z : Space d × Space d =>
        (skewField (z.1-z.2) (G z.1) i j)^2) (volume.prod μ) :=
    (hskew i j).integrable_sq
  have hhalf : Integrable
      (fun z : Space d × Space d =>
        half (fun i j => (skewField (z.1-z.2) (G z.1) i j)^2))
      (volume.prod μ) := by
    unfold half
    exact (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hsq i j).div_const 2
  have hcost : Integrable
      (fun z : Space d × Space d => tensorForm (z.1-z.2) (G z.1))
      (volume.prod μ) := by
    convert hhalf.const_mul (1 / order d) using 1
    ext z
    exact tensor_skew (z.1-z.2) (G z.1)
  have hnonneg : ∀ z : Space d × Space d,
      0 ≤ tensorForm (z.1-z.2) (G z.1) := fun z =>
    tensorForm_nonneg (z.1-z.2) (G z.1) hd
  have hf : AEMeasurable
      (fun z : Space d × Space d => ENNReal.ofReal
        (tensorForm (z.1-z.2) (G z.1))) (volume.prod μ) :=
    hcost.aemeasurable.ennreal_ofReal
  have hprod : gradientCost μ G =
      ∫⁻ z : Space d × Space d, ENNReal.ofReal
        (tensorForm (z.1-z.2) (G z.1)) ∂(volume.prod μ) := by
    unfold gradientCost
    rw [← lintegral_prod _ hf]
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal hcost
    (ae_of_all _ hnonneg)]
  exact ENNReal.ofReal_ne_top

end
end Landau.Velocity.ArticleFlow
