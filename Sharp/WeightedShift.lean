module
public import Sharp.FourierSplit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000



theorem weighted_shift {P : Measure ℝ} [IsProbabilityMeasure P]
    {f w : ℝ → ℝ} (hm : Measurable f) (hi : Integrable f)
    (hw : Measurable w) (hp : Integrable w P) :
    Integrable (fun z => ∫ x, w x*f (z-x) ∂P) ∧
      (∫ z, ∫ x, w x*f (z-x) ∂P) = (∫ x, w x ∂P)*(∫ z, f z) := by
  let F := fun p : ℝ × ℝ => w p.2*f (p.1-p.2)
  have hFm : Measurable F := (hw.comp measurable_snd).mul
    (hm.comp (measurable_fst.sub measurable_snd))
  have hF : Integrable F (volume.prod P) := by
    apply (integrable_prod_iff' hFm.aestronglyMeasurable).2
    constructor
    · filter_upwards with x
      exact ((measurePreserving_sub_right volume x).integrable_comp_of_integrable hi).const_mul (w x)
    apply (hp.norm.mul_const (∫ z, ‖f z‖)).congr
    filter_upwards with x
    dsimp only [F]
    simp_rw [norm_mul]
    rw [integral_const_mul,integral_sub_right_eq_self (fun z => ‖f z‖)]
  refine ⟨hF.integral_prod_left,?_⟩
  refine ((integral_prod F hF).symm.trans (integral_prod_symm F hF)).trans ?_
  dsimp only [F]
  simp_rw [integral_const_mul,integral_sub_right_eq_self f,integral_mul_const]

#print axioms weighted_shift

end
end Landau.Sharp
