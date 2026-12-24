module

public import Landau.LogBounds

@[expose] public section

/-!
# Integrability of the Gaussian upper bounds

The integral of the envelope is exactly constant in time. After the
change x = r y + z the only moment of y of order two is its trace.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {d : ℕ} {μ : Measure (Space d)} {p : Space d → ℝ} (r : ℝ)

def envelopeMass (r : ℝ) (p : Space d → ℝ) :=
  (1 + r^2*d) * (∫ z, p z) + ∑ i, ∫ z, z i*(z i*p z)

theorem Standard.mean_average_weighted (h : Standard μ) (hp : GaussTerm p) :
    Mean volume (envelopeMass r p) (fun x => momentWeight x * average μ r p x) := by
  let _ := h.prob
  have hm : Mean volume (∫ z, p z) p := ⟨hp.integrable,rfl⟩
  have h₁ (i : Fin d) : Mean volume (∫ z, z i * p z) (fun z => z i * p z) :=
    ⟨(hp.coord i).integrable,rfl⟩
  have h₂ (i : Fin d) : Mean volume (∫ z, z i*(z i*p z)) (fun z => z i*(z i*p z)) :=
    ⟨((hp.coord i).coord i).integrable,rfl⟩
  have he := (Mean.const (μ := μ) 1).shift hm r
  have hb := (h.total.shift hm r).scale (r^2)
  have hc := (Mean.univ fun i => (h.mean_centered i).shift (h₁ i) r).scale (2*r)
  have hz := Mean.univ fun i => (Mean.const (μ := μ) 1).shift (h₂ i) r
  have H := (((he.add hb).add hc).add hz)
  have hv : Mean (μ.prod volume) (envelopeMass r p)
      (fun q => momentWeight q.2*p (q.2-r • q.1)) := by
    refine (H.change_value ?_).congr ?_
    · simp only [envelopeMass,zero_mul,one_mul,Finset.sum_const_zero]
      ring
    · rintro ⟨y,x⟩
      simp only [momentWeight,r2,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,one_mul,add_mul,
        Finset.sum_mul,Finset.mul_sum,add_assoc]
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  refine hv.marginal.congr fun x => ?_
  change (∫ y, momentWeight x*p (x-r • y) ∂μ) = _
  rw [integral_const_mul]
  rfl

variable {r s a b : ℝ} {ν : Curve d} {F : Path d}

theorem NormalizedWeak.integrable_majorant (h : NormalizedWeak ν)
    (hp : GaussTerm p) (ha : 0 ≤ a)
    (hn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ momentWeight x * average (ν t) r p x) :
    Integrable (fun z : Phase d => momentWeight z.2 * average (ν z.1) r p z.2) (slab a b) := by
  have hs : window (d := d) a b ⊆ Ici (0:ℝ) ×ˢ univ :=
    prod_mono (fun _ ht => ha.trans ht.1) Subset.rfl
  have hw : Continuous (fun z : Phase d => momentWeight z.2) := by
    unfold momentWeight
    exact continuous_const.add (smooth_r2.continuous.comp continuous_snd)
  have hm := window_measurable (hw.continuousOn.mul ((h.continuous_average r hp).mono hs))
  apply (integrable_prod_iff (f := fun z : Phase d => momentWeight z.2 * average (ν z.1) r p z.2) hm).mpr
  constructor
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      ((h.normal t (ha.trans ht.1)).mean_average_weighted r hp).integrable
  · refine (integrable_const (envelopeMass r p)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht' := ha.trans ht.1
    simp_rw [Real.norm_eq_abs,fun x => abs_of_nonneg (hn t ht' x)]
    exact ((h.normal t ht').mean_average_weighted r hp).value.symm

theorem Envelope.integrable (h : Envelope ν r s momentWeight F) (hw : NormalizedWeak ν)
    (ha : 0 ≤ a) (hc : ContinuousOn (fun z : Phase d => mix (ν z.1) r s z.2 * F z.1 z.2)
      (window a b)) : Integrable (fun z : Phase d => mix (ν z.1) r s z.2 * F z.1 z.2)
      (slab a b) := by
  obtain ⟨p,hp,hb⟩ := h
  have hi := hw.integrable_majorant (r := r) (b := b) hp ha
    (fun t ht x => (norm_nonneg _).trans (hb t ht (hw.normal t ht) x))
  refine hi.mono' (window_measurable hc) ?_
  filter_upwards [ae_window] with z hz
  exact hb _ (ha.trans hz.1.1) (hw.normal _ (ha.trans hz.1.1)) z.2

theorem Envelope.square_mem {t : ℝ} (h : Squared ν r s momentWeight F)
    (ht : 0 ≤ t) (hn : Standard (ν t)) (hs : 0 < s) (hc : Continuous (F t)) :
    MemLp (F t) 2 (law (logMix (ν t) r s)) := by
  let _ := hn.prob
  obtain ⟨p,hp,hb⟩ := h
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable,
    law_integrable (smooth_logMix (ν t) r hs)]
  simp_rw [exp_logMix (ν t) r hs]
  exact (hn.mean_average_weighted r hp).integrable.mono'
    ((smooth_mix r (ν t) hs).continuous.mul (hc.pow 2)).aestronglyMeasurable
    (ae_of_all _ (hb _ ht hn))

end
end Landau.Velocity
