module
public import Sharp.TagHeatDerivative27
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Restart

/-- A continuous source removes a single possible break in the time derivative.
The integral is based at the break, so neither open interval crosses it. -/
theorem remove_break {F G : ℝ → ℝ} (ha : 0 < a)
    (hf : ContinuousOn F (Ici 0)) (hg : ContinuousOn G (Ici 0))
    (hd : ∀ u : ℝ, 0 < u → u ≠ a → HasDerivAt F (G u) u) :
    HasDerivAt F (G a) a := by
  have hi := (hg.mono (show Icc a a ⊆ Ici 0 from fun _ hx =>
    ha.le.trans hx.1)).intervalIntegrable_of_Icc (μ := volume) le_rfl
  have h := intervalIntegral.integral_hasDerivAt_right hi
    ((hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi a ha)
    (hg.continuousAt (Ici_mem_nhds ha))
  apply (h.add_const (F a)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ha] with x hx
  suffices (∫ y in a..x, G y) = F x - F a by rw [this,sub_add_cancel]
  rcases le_total a x with hax | hxa
  · have hs : Icc a x ⊆ Ici 0 := fun _ ht => ha.le.trans ht.1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax (hf.mono hs)
      (fun y hy => hd y (ha.trans hy.1) hy.1.ne')
      ((hg.mono hs).intervalIntegrable_of_Icc hax)
  · have hs : Icc x a ⊆ Ici 0 := fun _ ht => (le_of_lt hx).trans ht.1
    rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxa (hf.mono hs)
        (fun y hy => hd y (lt_trans hx hy.1) hy.2.ne)
        ((hg.mono hs).intervalIntegrable_of_Icc hxa),neg_sub]

variable {ξ : Curve d} {M : ℝ → Fin d → ℝ}

def splice (a : ℝ) (ν ξ : Curve d) : Curve d :=
  fun t => if t ≤ a then ν t else ξ (t-a)

theorem left (ν ξ : Curve d) (ht : t ≤ a) : splice a ν ξ t = ν t := ite_eq_left ht

theorem right (h₀ : ξ 0 = ν a) (ht : a ≤ t) : splice a ν ξ t = ξ (t-a) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [left _ _ le_rfl, sub_self, h₀]
  · exact ite_eq_right ht.not_ge

theorem linear (ha : 0 < a) (hM : ∀ i, Continuous (fun t => M t i))
    (hν : LinearLaw M ν) (hξ : LinearLaw (fun r => M (a+r)) ξ) (h₀ : ξ 0 = ν a) :
    LinearLaw M (splice a ν ξ) := by
  have hp : ∀ t, 0 ≤ t → IsProbabilityMeasure (splice a ν ξ t) := by
    intro t ht
    rcases le_total t a with h | h
    · rw [left ν ξ h]; exact hν.prob _ ht
    · rw [right h₀ h]; exact hξ.prob _ (sub_nonneg.mpr h)
  have hc : ∀ f : Space d → ℝ, Continuous f → HasCompactSupport f →
      ContinuousOn (fun t => pairing (splice a ν ξ t) f) (Ici 0) := by
    intro f hf hk
    have hl : ContinuousOn (fun t => pairing (splice a ν ξ t) f) (Icc 0 a) :=
      ((hν.cont f hf hk).mono Icc_subset_Ici_self).congr fun t ht => by rw [left _ _ ht.2]
    have hr : ContinuousOn (fun t => pairing (splice a ν ξ t) f) (Ici a) := by
      have hs : Continuous (fun t : ℝ => t-a) := by fun_prop
      refine ((hξ.cont f hf hk).comp hs.continuousOn
        (show MapsTo (fun t => t-a) (Ici a) (Ici 0) from
          fun _ ht => sub_nonneg.mpr ht)).congr ?_
      intro t ht
      simp only [Function.comp_apply,right h₀ (show a ≤ t from ht)]
    refine (hl.union_of_isClosed hr isClosed_Icc isClosed_Ici).mono ?_
    intro t ht
    exact (le_total t a).imp (fun h => ⟨ht,h⟩) (fun h => h)
  refine ⟨hν.dim,hp,?_,?_,hc,?_⟩
  · intro t ht
    rcases le_total t a with h | h
    · rw [left ν ξ h]; exact hν.second _ ht
    · rw [right h₀ h]; exact hξ.second _ (sub_nonneg.mpr h)
  · intro b hb
    obtain ⟨C,hC⟩ := hν.bounded b hb
    obtain ⟨B,hB⟩ := hξ.bounded b hb
    refine ⟨max C B,fun t ht => ?_⟩
    rcases le_total t a with h | h
    · rw [left ν ξ h]; exact (hC t ht).trans (le_max_left _ _)
    · rw [right h₀ h]
      exact (hB _ ⟨sub_nonneg.mpr h,(sub_le_self t ha.le).trans ht.2⟩).trans (le_max_right _ _)
  intro φ hφ hk
  have hf := hc φ hφ.continuous hk
  have hg := tag_rhs_cont hφ hk hM hp hc
  have hd : ∀ u : ℝ, 0 < u → u ≠ a → HasDerivAt (fun s => pairing (splice a ν ξ s) φ)
      (pairing (splice a ν ξ u) (Landau.Velocity.backward (M u) φ)) u := by
    intro u hu hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [left ν ξ h.le]
      apply (tagLinear_fixedTest_deriv hν hM hφ hk hu).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with s hs
      rw [left ν ξ (le_of_lt hs)]
    · have hm : ∀ i, Continuous (fun r => M (a+r) i) :=
        fun i => (hM i).comp (continuous_const.add continuous_id')
      have hx := tagLinear_fixedTest_deriv hξ hm hφ hk (sub_pos.mpr h)
      have hy := hx.comp u ((hasDerivAt_id' u).sub_const a)
      rw [add_sub_cancel, mul_one] at hy
      rw [right h₀ h.le]
      apply hy.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with s hs
      rw [right h₀ (le_of_lt hs)]; rfl
  refine TimeEquation.of_deriv hf hg fun t ht => ?_
  by_cases h : t = a
  · subst t; exact remove_break ha hf hg hd
  exact hd _ ht h

#print axioms linear

end Restart

end
end Landau.Sharp
