module
public import Sharp.Quadrature
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Lift

open Landau.Velocity.Atom

/-- No support restriction. An exact change of weights preserving the
mass and all features simultaneously reduces the assertion to a compact
image of a closed ball. -/
theorem hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] {F : Space d → E}
    (hf : Continuous F) (hi : Integrable F μ) :
    (∫ x, F x ∂μ) ∈ convexHull ℝ (Set.range F) := by
  let A (k : ℕ) := Metric.closedBall (0 : Space d) (k:ℝ)
  have hA (k) : MeasurableSet (A k) := Metric.isClosed_closedBall.measurableSet
  have hmono (i j : ℕ) (hij : i ≤ j) : A i ⊆ A j :=
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij)
  have hcover (x : Space d) : ∃ k, x ∈ A k := by
    obtain ⟨k,hk⟩ := exists_nat_ge ‖x‖
    exact ⟨k,Metric.mem_closedBall.mpr (by rwa [dist_zero_right])⟩
  let G := fun x => (F x,(1:ℝ))
  have hg : Integrable G μ := hi.prodMk (integrable_const 1)
  obtain ⟨w,hw,hb,hk,he,_⟩ := exists_compactly_supported_reweights hg hA hmono hcover
  obtain ⟨k,hk⟩ := hk 0
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (w 0 x))
  have hw0 (x : Space d) : 0 ≤ w 0 x := (hb 0 x).1
  have hwi : Integrable (fun x => w 0 x • G x) μ := by
    apply hg.bdd_smul 2 (hw 0).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hw0 x)]
    exact (hb 0 x).2
  have hmass : ∫ x, w 0 x ∂μ = 1 := by
    have hh := congrArg Prod.snd (he 0)
    rw [snd_integral hwi,snd_integral hg] at hh
    simpa [G] using hh
  have hwint : Integrable (w 0) μ := by simpa [G] using hwi.snd
  have : IsProbabilityMeasure ρ := by
    constructor
    unfold ρ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwint (ae_of_all _ hw0),hmass]
    simp
  have hρ : Integrable F ρ := by
    unfold ρ
    apply (integrable_withDensity_iff_integrable_smul' (hw 0).ennreal_ofReal
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa [G,ENNReal.toReal_ofReal (hw0 _)] using hwi.fst
  have eq : (∫ x, F x ∂ρ) = ∫ x, F x ∂μ := by
    have hh := congrArg Prod.fst (he 0)
    rw [fst_integral hwi,fst_integral hg] at hh
    unfold ρ
    rw [integral_withDensity_eq_integral_toReal_smul (hw 0).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa [G,ENNReal.toReal_ofReal (hw0 _)] using hh
  have hm : ∀ᵐ x ∂ρ, x ∈ A k := by
    rw [ae_iff]
    change ρ (A k)ᶜ = 0
    unfold ρ
    rw [withDensity_apply _ (hA k).compl]
    refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans lintegral_zero
    filter_upwards [ae_restrict_mem (hA k).compl] with x hx
    simp [hk x hx]
  have hc : IsCompact (F '' A k) := (isCompact_closedBall _ _).image hf
  rw [← eq]
  apply convexHull_mono (s:=F '' A k) (Set.image_subset_range _ _)
  apply (convex_convexHull ℝ _).integral_mem (compact_hull hc).isClosed _ hρ
  filter_upwards [hm] with x hx
  exact subset_convexHull ℝ _ ⟨x,hx,rfl⟩

#print axioms hull

end Lift

end
end Landau.Sharp
