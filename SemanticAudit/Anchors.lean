module

public import SemanticAudit.Decay

@[expose] public section

/-! Finite classical collision integral controls all translations and rotations. -/

namespace Landau.Velocity.ArticleFlow
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000

open Landau Angular

variable {d : ℕ} {μ : Measure (Space d)} {p : VectorField d} {ρ : Space d → ℝ}

/-- A single summand of the antisymmetric matrix costs at most the full sum. -/
theorem skew_le (hd : 2 ≤ d) (z y : Space d) (i j : Fin d) :
    skewField z y i j ^ 2 ≤ (4 * order d) * ((1/2) * tensorForm z y) := by
  have ho := order_pos hd
  rw [tensor_skew, half]
  have h1 : skewField z y i j ^ 2 ≤ ∑ l, skewField z y i l ^ 2 :=
    Finset.single_le_sum (f := fun l => (skewField z y i l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ l, skewField z y i l ^ 2) ≤ ∑ k, ∑ l, skewField z y k l ^ 2 :=
    Finset.single_le_sum (f := fun k => ∑ l, skewField z y k l ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply (h1.trans h2).trans_eq
  field_simp
  ring

def pairCost (p : VectorField d) (z : Space d × Space d) :=
  (1/2 : ℝ) * tensorForm (z.1-z.2) (p z.1-p z.2)

theorem pair_integrable [IsFiniteMeasure μ] (hd : 2 ≤ d) (hp : AEMeasurable p μ)
    (hf : collisionProduction μ p ≠ ⊤) : Integrable (pairCost p) (μ.prod μ) := by
  have hm : AEMeasurable (fun z : Space d × Space d =>
      (z.1-z.2,p z.1-p z.2)) (μ.prod μ) :=
    (continuous_fst.sub continuous_snd).aemeasurable.prodMk (hp.comp_fst.sub hp.comp_snd)
  have hf' := Article.continuous_form.measurable.comp_aemeasurable hm
  have hsame : pairCost p = (fun z => (1/2 : ℝ) *
      Paper.form (z.1-z.2) (p z.1-p z.2)) := rfl
  have ha : AEMeasurable (pairCost p) (μ.prod μ) := by
    rw [hsame]
    exact aemeasurable_const.mul hf'
  have hn : 0 ≤ᵐ[μ.prod μ] pairCost p :=
    ae_of_all _ fun _ => mul_nonneg (by norm_num) (tensorForm_nonneg _ _ hd)
  refine ⟨ha.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  rw [lintegral_prod _ ha.ennreal_ofReal]
  exact lt_top_iff_ne_top.mpr hf

/-- A good anchor w gives an L² estimate for the wedge with v-w. -/
def Anchor (μ : Measure (Space d)) (p : VectorField d) (w : Space d) :=
  ∀ i j, MemLp (fun v => skewField (v-w) (p v) i j) 2 μ

theorem anchor [IsFiniteMeasure μ] (hd : 2 ≤ d) (hμ : SecondMoments μ)
    (hp : AEMeasurable p μ) {w : Space d}
    (hw : Integrable (fun v => pairCost p (v,w)) μ) : Anchor μ p w := by
  intro i j
  let f (v : Space d) := skewField (v-w) (p v-p w) i j
  have hsm : AEStronglyMeasurable f μ := by
    have hc : Continuous (fun z : Space d × Space d => skewField z.1 z.2 i j) := by
      unfold skewField
      fun_prop
    have hvw : AEMeasurable (fun v : Space d => (v-w,p v-p w)) μ :=
      (measurable_id.aemeasurable.sub aemeasurable_const).prodMk (hp.sub aemeasurable_const)
    exact (hc.measurable.comp_aemeasurable hvw).aestronglyMeasurable
  have hm : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq hsm).mpr
    refine (hw.const_mul (4 * order d)).mono' (hsm.pow 2) ?_
    apply ae_of_all
    intro v
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact skew_le hd _ _ i j
  have hc (k : Fin d) : MemLp (fun v : Space d => v k - w k) 2 μ :=
    (hμ.velocity k).sub (memLp_const _)
  have he : (fun v => skewField (v-w) (p v) i j) =
      (fun v => f v + ((v i-w i) * p w j - (v j-w j) * p w i)) := by
    funext v
    simp only [f,skewField,Pi.sub_apply]
    ring
  rw [he]
  exact hm.add (((hc i).mul_const _).sub ((hc j).mul_const _))

theorem anchor_ae (hd : 2 ≤ d) (hh : Density ρ)
    (h₂ : SecondMoments (densityMeasure ρ)) (hρ : ∀ x, 0 < ρ x)
    (hp : AEMeasurable p volume) (hf : collisionProduction (densityMeasure ρ) p ≠ ⊤) :
    ∀ᵐ w ∂volume, Anchor (densityMeasure ρ) p w := by
  let _ := hh.finite
  have hp' := hp.mono_ac (density_ac ρ)
  have ha : ∀ᵐ w ∂densityMeasure ρ, Anchor (densityMeasure ρ) p w :=
    (pair_integrable hd hp' hf).prod_left_ae.mono fun _ hw => anchor hd h₂ hp' hw
  have ha' := (ae_withDensity_iff' hh.integrable.aemeasurable.ennreal_ofReal).mp ha
  exact ha'.mono fun w hw => hw (ENNReal.ofReal_pos.mpr (hρ w)).ne'

/-- Full Lebesgue measure allows the two anchors w and w+eᵢ simultaneously. -/
theorem from_anchors (hd : 2 ≤ d) (ha : ∀ᵐ w ∂volume, Anchor μ p w) :
    ∀ c, MemLp (fieldComponent p c) 2 μ := by
  have hn : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hcoord (j : Fin d) : MemLp (fun v => p v j) 2 μ := by
    obtain ⟨i,hij⟩ := exists_ne j
    let e : Space d := Pi.single i 1
    obtain ⟨w,h0,h1⟩ := (ha.and
      ((measurePreserving_add_right volume e).quasiMeasurePreserving.ae ha)).exists
    have he : (fun v => p v j) =
        (fun v => skewField (v-w) (p v) i j - skewField (v-(w+e)) (p v) i j) := by
      funext v
      simp [skewField,e,hij.symm]
      ring
    rw [he]
    exact (h0 i j).sub (h1 i j)
  rintro (i|⟨i,j⟩)
  · exact hcoord i
  obtain ⟨w,hw⟩ := ha.exists
  have he : fieldComponent p (.inr (i,j)) =
      fun v => skewField (v-w) (p v) i j + (w i*p v j - w j*p v i) := by
    funext v
    simp only [fieldComponent,channelField,skewField,Pi.sub_apply]
    ring
  rw [he]
  exact (hw i j).add (((hcoord j).const_mul _).sub ((hcoord i).const_mul _))

end
end Landau.Velocity.ArticleFlow
