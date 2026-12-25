module
public import Sharp.Reduction
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {Y : Ω × Ξ → Space d} {U : Channel d → Ω × Ξ → ℝ}

/-- Mix the channel identities, without any bound on a single component
and without interchanging differentiation and an outer integral. -/
theorem mix_score_tests (hy : Measurable Y) (hu : ∀ c, MemLp (U c) 2 (P.prod Q))
    (ht : ∀ c n x, ∀ᵐ a ∂P,
      (∫ z, kernel (regR n) (regS n) x (Y (a,z)) * U c (a,z) ∂Q) =
        ∫ z, X c (kernel (regR n) (regS n) x) (Y (a,z)) ∂Q) :
    WeakScores (P.prod Q) Y U := by
  let μ := (P.prod Q).map Y
  have hY : MeasurePreserving Y (P.prod Q) μ := ⟨hy,rfl⟩
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    hy.aemeasurable).mpr inferInstance
  intro c
  refine ⟨hu c,fun n x => ?_⟩
  have hp := (rescaling_reg n).2.1
  let k := kernel (regR n) (regS n) x
  have hi : Integrable (fun p => k (Y p) * U c p) (P.prod Q) := by
    apply ((hu c).integrable (by norm_num)).bdd_mul
      ((smooth_kernel_right _ _ _).continuous.measurable.comp hy).aestronglyMeasurable
      (c := (Real.sqrt (Real.pi*(2*regS n)))⁻¹ ^ d)
    refine ae_of_all _ fun p => ?_
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (kernel_pos _ _ _ hp)]
    exact gauss_bound _ hp
  have hj := ((channel_kernel μ c x (regR n) hp).preserving hY).integrable
  rw [integral_prod _ hi, integral_prod _ hj]
  exact integral_congr_ae (ht c n x)

theorem mix_weak_scores (hy : Measurable Y) (hu : ∀ c, MemLp (U c) 2 (P.prod Q))
    (hf : ∀ᵐ a ∂P, WeakScores Q (fun z => Y (a,z)) (fun c z => U c (a,z))) :
    WeakScores (P.prod Q) Y U :=
  mix_score_tests hy hu fun c n x => hf.mono fun _ h => (h c).2 n x

/-- The cost of the unprojected score is exactly the average of the
fiber costs. A gain by conditioning has to be accounted for separately. -/
theorem mix_score_cost (hu : ∀ c, MemLp (U c) 2 (P.prod Q)) (M : Fin d → ℝ) (r : ℝ) :
    scoreCost (P.prod Q) M r U =
      ∫ a, scoreCost Q M r (fun c z => U c (a,z)) ∂P := by
  unfold scoreCost
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, integral_prod _ (hu c).integrable_sq]
  intro c _
  exact ((hu c).integrable_sq.integral_prod_left).const_mul _

#print axioms mix_score_tests
#print axioms mix_weak_scores
#print axioms mix_score_cost
end
end Landau.Sharp
