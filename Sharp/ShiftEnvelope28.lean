module
public import Sharp.ShiftConditional28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Y V : Ω → Space d} {q : ℝ}

/-- A nonnegative envelope need only have an integrable upper bound on
its space integral for each sample. -/
theorem spatial_envelope {F : Space d → Ω → ℝ} {D : Ω → ℝ}
    (hm : Measurable (Function.uncurry F)) (hp : ∀ x w, 0 ≤ F x w)
    (hD : Integrable D ρ)
    (hb : ∀ w, Integrable (fun x => F x w) ∧ (∫ x, F x w) ≤ D w) :
    Integrable (Function.uncurry F) (volume.prod ρ) ∧
    Integrable (fun x => ∫ w, F x w ∂ρ) ∧
    (∫ x, ∫ w, F x w ∂ρ) ≤ ∫ w, D w ∂ρ := by
  have hp' (w : Ω) : 0 ≤ ∫ x, F x w := integral_nonneg fun x => hp x w
  have hI : Integrable (fun w => ∫ x, F x w) ρ := by
    refine hD.mono' hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hp' w)]
    exact (hb w).2
  have hJ : Integrable (Function.uncurry F) (volume.prod ρ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun w => (hb w).1,?_⟩
    simpa only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (hp _ _)] using hI
  refine ⟨hJ,hJ.integral_prod_left,?_⟩
  rw [integral_integral_swap hJ]
  exact integral_mono hI hD fun w => (hb w).2

theorem gauss_center_int (ρ : Measure Ω) [IsProbabilityMeasure ρ] (hY : Measurable Y)
    (hs : 0 < s) (x : Space d) :
    Integrable (fun w => gauss s (x-Y w)) ρ := by
  have hm : Measurable (fun w => gauss s (x-Y w)) :=
    (smooth_gauss s).continuous.measurable.comp (measurable_const.sub hY)
  refine (integrable_const (μ := ρ) ((Real.sqrt (Real.pi*(2*s)))⁻¹^d)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (gauss_pos _ hs)]
  exact gauss_bound _ hs

theorem gauss_center_spatial (ρ : Measure Ω) [IsProbabilityMeasure ρ] (hY : Measurable Y)
    (hs : 0 < s) : Integrable (fun x => ∫ w, gauss s (x-Y w) ∂ρ) := by
  have hm : Measurable (Function.uncurry (fun x w => gauss s (x-Y w))) :=
    (smooth_gauss s).continuous.measurable.comp (measurable_fst.sub (hY.comp measurable_snd))
  refine (spatial_envelope hm (fun x w => (gauss_pos _ hs).le)
    (integrable_const (μ := ρ) (1:ℝ)) (fun w => ?_)).2.1
  have hi := integrable_kernel (Y w) 1 hs
  have he := integral_kernel (Y w) 1 hs
  simpa only [kernel,one_smul] using And.intro hi he.le

def place (q : ℝ) (Y V : Ω → Space d) (z : ℝ) (w : Ω) := Y w + (q*z) • V w
def ray (q : ℝ) (Y V : Ω → Space d) (z : ℝ) (x : Space d) (w : Ω) :=
  move (q⁻¹ • (x-Y w)) (V w) z

theorem place_meas (hY : Measurable Y) (hV : Measurable V) (q z : ℝ) :
    Measurable (place q Y V z) := by unfold place; fun_prop

theorem ray_meas (hY : Measurable Y) (hV : Measurable V) (q z : ℝ) :
    Measurable (Function.uncurry (ray q Y V z)) := by
  unfold Function.uncurry ray move
  fun_prop

omit [MeasurableSpace Ω]

theorem ray_scaled (hq : 0 < q) (Y V : Ω → Space d) (z : ℝ) (x : Space d) (w : Ω) :
    q • ray q Y V z x w = x - place q Y V z w := by
  unfold ray move place
  rw [smul_sub,smul_inv_smul₀ hq.ne',smul_smul]
  abel

theorem ray_eq (hq : 0 < q) (Y V : Ω → Space d) (z : ℝ) (x : Space d) (w : Ω) :
    ray q Y V z x w = q⁻¹ • (x - place q Y V z w) := by
  rw [← ray_scaled hq,inv_smul_smul₀ hq.ne']

theorem ray_add (q : ℝ) (Y V : Ω → Space d) (t z : ℝ) (x : Space d) (w : Ω) :
    ray q Y V z x w = move (ray q Y V t x w) (V w) (z-t) := by
  unfold ray move
  rw [sub_smul]
  abel

#print axioms spatial_envelope

end Shift

end
end Landau.Sharp
