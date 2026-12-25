module
public import Sharp.Duality
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} [NeZero d] (E : Experiment d)
  {μ ρ : Measure (Space d)} {t : ℝ}

def pullTest (μ : Measure (Space d)) (t : ℝ) (f : BTest d) (z : Space d) : ℝ :=
  ∫ w, f (E.velocity μ t (w,z)) ∂E.P

theorem pullTest_continuous (μ : Measure (Space d)) (t : ℝ) (f : BTest d) :
    Continuous (pullTest E μ t f) := by
  have hY : Measurable (E.velocity μ t) := E.flow_meas _ _
  apply continuous_of_dominated (F := fun z w => f (E.velocity μ t (w,z)))
    (bound := fun _ => ‖f‖)
  · exact fun z => (f.continuous.measurable.comp
      (hY.comp measurable_prodMk_right)).aestronglyMeasurable
  · exact fun z => ae_of_all _ fun w => f.norm_coe_le_norm _
  · exact integrable_const _
  refine ae_of_all _ fun w => f.continuous.comp ?_
  change Continuous (fun z => E.flow (physical_affine μ) t (w,z))
  simp only [Experiment.flow_eval,interpolate]
  fun_prop

theorem pullTest_integral (hs : Standard ρ) (hm : diffusivity ρ = diffusivity μ)
    (t : ℝ) (f : BTest d) :
    (∫ z, pullTest E μ t f z ∂ρ) = ∫ y, f y ∂E.pathLaw ρ t := by
  have := hs.prob
  have hY : Measurable (E.velocity μ t) := E.flow_meas _ _
  have hi : Integrable (fun p => f (E.velocity μ t p)) (E.P.prod ρ) :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hY).aestronglyMeasurable
      (ae_of_all _ fun p => f.norm_coe_le_norm _)
  rw [Experiment.pathLaw,identical_velocity E hm,integral_map hY.aemeasurable
    f.continuous.aestronglyMeasurable,integral_prod_symm _ hi]
  rfl

#print axioms pullTest_continuous
#print axioms pullTest_integral
end
end Landau.Sharp
